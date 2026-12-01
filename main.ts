// main.ts — Rubik's Cube solver: Herbert Kociemba's two-phase algorithm,
// implemented from scratch in this session.
//
// Strategy (what the score rewards): points = 200 + 800 * min(1, par/moves)^2,
// par = scramble length - 2 (14..16), so every move saved is worth a lot.
// The solver therefore searches for the SHORTEST solution it can find inside a
// fixed, deterministic node budget (never the wall clock: two executions must
// write the same bytes):
//   * phase 1: IDA* to the G1 subgroup (corners/edges oriented, slice edges in
//     the middle slice), collecting many endpoints, not just the first;
//   * phase 2: IDA* inside G1 on every promising endpoint, always trying to
//     beat the incumbent solution (improvement search);
//   * several whole-cube views (the cube and its inverse, plus rotated axes)
//     because two-phase behaves differently on each.
// Tables (move tables + pruning tables) are computed at startup by BFS, so the
// entry ships no lookup data at all.
//
// Input:  /input/<id>/cube.txt (54-letter facelet string, Kociemba order)
// Output: /output/<id>/solution.txt (move string, half-turn metric)
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- cube model
// Faces U R F D L B = 0..5. Move m = face*3 + power (0 = quarter turn
// clockwise as seen looking at the face, 1 = half turn, 2 = counter-quarter).
// The six quarter turns, as cubie permutations + orientation deltas. These are
// the standard definitions of the face turns (the same data every Kociemba
// implementation uses): newCp[to] = oldCp[QCP[face][to]], and similarly for
// the other three arrays, with orientation added mod 3 (corners) / mod 2.
const QCP = [
  [3, 0, 1, 2, 4, 5, 6, 7], // U
  [4, 1, 2, 0, 7, 5, 6, 3], // R
  [1, 5, 2, 3, 0, 4, 6, 7], // F
  [0, 1, 2, 3, 5, 6, 7, 4], // D
  [0, 2, 6, 3, 4, 1, 5, 7], // L
  [0, 1, 3, 7, 4, 5, 2, 6], // B
];
const QCO = [
  [0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 0, 1, 1, 0, 0, 2],
  [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 2, 1, 0],
  [0, 0, 1, 2, 0, 0, 2, 1],
];
const QEP = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11],
  [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11],
  [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11],
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11],
  [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7],
];
const QEO = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];

// All 18 moves, built at startup by composing the quarter turn (power+1)
// times. MCP[m] etc. are the full permutation + orientation delta of move m.
const MCP = new Array(18);
const MCO = new Array(18);
const MEP = new Array(18);
const MEO = new Array(18);
{
  const id8 = [0, 1, 2, 3, 4, 5, 6, 7];
  const id12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
  const z8 = [0, 0, 0, 0, 0, 0, 0, 0];
  const z12 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  // compose(A, B) = apply A, then B. Returns {cp, co, ep, eo}.
  const compose = (A, B) => {
    const cp = new Array(8);
    const co = new Array(8);
    const ep = new Array(12);
    const eo = new Array(12);
    for (let to = 0; to < 8; to++) {
      cp[to] = A.cp[B.cp[to]];
      co[to] = (A.co[B.cp[to]] + B.co[to]) % 3;
    }
    for (let to = 0; to < 12; to++) {
      ep[to] = A.ep[B.ep[to]];
      eo[to] = (A.eo[B.ep[to]] + B.eo[to]) % 2;
    }
    return { cp, co, ep, eo };
  };
  for (let f = 0; f < 6; f++) {
    const q = { cp: QCP[f], co: QCO[f], ep: QEP[f], eo: QEO[f] };
    let cur = { cp: id8.slice(), co: z8.slice(), ep: id12.slice(), eo: z12.slice() };
    for (let p = 0; p < 3; p++) {
      cur = compose(cur, q);
      const m = f * 3 + p;
      MCP[m] = cur.cp;
      MCO[m] = cur.co;
      MEP[m] = cur.ep;
      MEO[m] = cur.eo;
    }
  }
}

// A cube: four flat arrays. cp/co for corners 0..7, ep/eo for edges 0..11.
function newCube() {
  return {
    cp: [0, 1, 2, 3, 4, 5, 6, 7],
    co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  };
}
function cloneCube(c) {
  return { cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() };
}
// Apply move m to cube c, in place.
function applyMove(c, m) {
  const cp = MCP[m];
  const co = MCO[m];
  const ep = MEP[m];
  const eo = MEO[m];
  const ocp = c.cp;
  const oco = c.co;
  const oep = c.ep;
  const oeo = c.eo;
  const ncp = new Array(8);
  const nco = new Array(8);
  const nep = new Array(12);
  const neo = new Array(12);
  for (let to = 0; to < 8; to++) {
    ncp[to] = ocp[cp[to]];
    nco[to] = (oco[cp[to]] + co[to]) % 3;
  }
  for (let to = 0; to < 12; to++) {
    nep[to] = oep[ep[to]];
    neo[to] = (oeo[ep[to]] + eo[to]) % 2;
  }
  c.cp = ncp;
  c.co = nco;
  c.ep = nep;
  c.eo = neo;
  return c;
}
function applyMoves(c, moves) {
  for (const m of moves) applyMove(c, m);
  return c;
}
// The inverse cube: the cube whose scramble undoes this one.
function inverseCube(c) {
  const inv = newCube();
  for (let i = 0; i < 8; i++) {
    inv.cp[c.cp[i]] = i;
    inv.co[c.cp[i]] = (3 - c.co[i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    inv.ep[c.ep[i]] = i;
    inv.eo[c.ep[i]] = c.eo[i];
  }
  return inv;
}
function isSolved(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

// Facelet conversion (Kociemba order U, R, F, D, L, B; 54 letters).
const FACES = 'URFDLB';
const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46],
  [32, 16], [28, 25], [30, 43], [34, 52],
  [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
function fromFacelets(s, loose) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  // A rotated cube has moved centres, so the centre check only applies to
  // strict (standard-frame) strings. Loose parsing reads the pieces by their
  // colours, which is valid for any real arrangement, rotated or not.
  if (!loose) for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = newCube();
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex(
      (cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2,
    );
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    c.cp[i] = j;
    c.co[i] = ori;
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]];
    const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) {
      j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a);
      o = 1;
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j;
    c.eo[i] = o;
  }
  if (!loose && toFacelets(c) !== s) return null;
  return c;
}
function toFacelets(c) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++)
    for (let n = 0; n < 3; n++)
      out[CORNER_FACELET[i][(n + c.co[i]) % 3]] = CORNER_COLOR[c.cp[i]][n];
  for (let i = 0; i < 12; i++)
    for (let n = 0; n < 2; n++)
      out[EDGE_FACELET[i][(n + c.eo[i]) % 2]] = EDGE_COLOR[c.ep[i]][n];
  return out.join('');
}
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
// Inverse of a move: same face, complementary power. A move of power p is
// (p+1) quarter turns, so its inverse is (3-p) quarter turns = power (2-p).
const INV_MOVE = new Array(18);
for (let m = 0; m < 18; m++) INV_MOVE[m] = (m / 3 | 0) * 3 + ((2 - (m % 3) + 3) % 3);
function invertMoves(moves) {
  const out = new Array(moves.length);
  for (let i = 0; i < moves.length; i++) out[moves.length - 1 - i] = INV_MOVE[moves[i]];
  return out;
}

// ---- whole-cube rotations (extra two-phase views) ----
// A rotation is a 3x3 matrix. Facelet geometry, from the net: U/D rows run
// B->F / F->B, R/F/L/B rows run top->bottom with U up. Facelet index =
// face*9 + row*3 + col. Returns [x, y, z, nx, ny, nz].
function faceletGeom(face, row, col) {
  switch (face) {
    case 0: return [col - 1, 1, row - 1, 0, 1, 0]; // U
    case 1: return [1, 1 - row, 1 - col, 1, 0, 0]; // R
    case 2: return [col - 1, 1 - row, 1, 0, 0, 1]; // F
    case 3: return [col - 1, -1, 1 - row, 0, -1, 0]; // D
    case 4: return [-1, 1 - row, col - 1, -1, 0, 0]; // L
    default: return [1 - col, 1 - row, -1, 0, 0, -1]; // B
  }
}
const FACE_NORMALS = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
function matVec(M, v) {
  return [
    M[0][0] * v[0] + M[0][1] * v[1] + M[0][2] * v[2],
    M[1][0] * v[0] + M[1][1] * v[1] + M[1][2] * v[2],
    M[2][0] * v[0] + M[2][1] * v[1] + M[2][2] * v[2],
  ];
}
function matMul(A, B) {
  const C = [[0, 0, 0], [0, 0, 0], [0, 0, 0]];
  for (let i = 0; i < 3; i++)
    for (let j = 0; j < 3; j++)
      for (let k = 0; k < 3; k++) C[i][j] += A[i][k] * B[k][j];
  return C;
}
// Build a rotation: perm[dest] = source facelet index, facePerm[f] = the face
// R sends face f to, invFacePerm the inverse map (for mapping moves back).
function buildRotation(M) {
  const byKey = new Map();
  for (let face = 0; face < 6; face++)
    for (let row = 0; row < 3; row++)
      for (let col = 0; col < 3; col++) {
        const g = faceletGeom(face, row, col);
        byKey.set(g.join(','), face * 9 + row * 3 + col);
      }
  const perm = new Array(54);
  for (let j = 0; j < 54; j++) {
    const face = (j / 9) | 0;
    const row = ((j % 9) / 3) | 0;
    const col = j % 3;
    const g = faceletGeom(face, row, col);
    const p2 = matVec(M, [g[0], g[1], g[2]]);
    const n2 = matVec(M, [g[3], g[4], g[5]]);
    perm[byKey.get([...p2, ...n2].join(','))] = j;
  }
  const facePerm = new Array(6);
  const invFacePerm = new Array(6);
  for (let f = 0; f < 6; f++) {
    const n2 = matVec(M, FACE_NORMALS[f]);
    const f2 = FACE_NORMALS.findIndex((n) => n[0] === n2[0] && n[1] === n2[1] && n[2] === n2[2]);
    facePerm[f] = f2;
    invFacePerm[f2] = f;
  }
  return { perm, facePerm, invFacePerm };
}
// X: quarter turn about the R-L axis (U -> F). Z: about the F-B axis (U -> L).
const ROT_X = [[1, 0, 0], [0, 0, -1], [0, 1, 0]];
const ROT_Z = [[0, -1, 0], [1, 0, 0], [0, 0, 1]];
const ROT_I = [[1, 0, 0], [0, 1, 0], [0, 0, 1]];
// The six views: the rotations that put each face on U.
const ROTATIONS = [
  buildRotation(ROT_I),
  buildRotation(ROT_X),
  buildRotation(matMul(ROT_X, ROT_X)),
  buildRotation(matMul(matMul(ROT_X, ROT_X), ROT_X)),
  buildRotation(ROT_Z),
  buildRotation(matMul(matMul(ROT_Z, ROT_Z), ROT_Z)),
];
function rotateCube(c, rot) {
  // phi_R: permute facelet positions by R, then relabel colours by facePerm.
  // The relabel restores standard centres, so phi_R(solved) = solved and
  // phi_R(m) = facePerm[m] for generators (verified by brute force over all
  // 6 rotations x 18 moves). A bare position permutation is NOT an
  // automorphism (it moves the centres); the relabel is essential.
  const s = toFacelets(c);
  const out = new Array(54);
  for (let i = 0; i < 54; i++) out[i] = FACES[rot.facePerm[FACES.indexOf(s[rot.perm[i]])]];
  return fromFacelets(out.join(''));
}
// Map a move list from a rotated frame back to the original cube.
function unrotateMoves(moves, rot) {
  return moves.map((m) => rot.invFacePerm[(m / 3) | 0] * 3 + (m % 3));
}

// ------------------------------------------------------------- coordinates
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
// C(n, k), 0 when n < k or k < 0.
function Cnk(n, k) {
  if (k < 0 || k > n) return 0;
  let r = 1;
  for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1);
  return r;
}
// Corner orientation: base-3 digits of the first 7 corners (0..2186).
function twistOf(co) {
  let t = 0;
  for (let i = 6; i >= 0; i--) t = t * 3 + co[i];
  return t;
}
// Edge orientation: bits of the first 11 edges (0..2047).
function flipOf(eo) {
  let f = 0;
  for (let i = 10; i >= 0; i--) f = (f << 1) | eo[i];
  return f;
}
// Middle-slice edges: rank of the 4 positions (among 12) holding slice edges
// (edge ids 8..11) as a combination (0..494). The rank is computed on
// REVERSED positions (p -> 11-p) so that 0 means the slice edges are in the
// middle layer (positions 8..11) — the G1 condition — and 494 means they
// are in the U layer. (The unreversed combination rank is 0 for the U layer,
// which would aim phase 1 at a non-G1 state.)
function sliceOf(ep) {
  const pos = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) pos.push(11 - i);
  pos.sort((a, b) => a - b);
  return Cnk(pos[0], 1) + Cnk(pos[1], 2) + Cnk(pos[2], 3) + Cnk(pos[3], 4);
}
// Lehmer-code rank of a permutation (0..n!-1).
function permRank(p) {
  const n = p.length;
  let r = 0;
  for (let i = 0; i < n - 1; i++) {
    let c = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) c++;
    r += c * FACT[n - 1 - i];
  }
  return r;
}
// Corner permutation rank (0..40319).
function cpRank(cp) {
  return permRank(cp);
}
// Permutation of the 8 U/D edges in positions 0..7 (0..40319).
function epRank(ep) {
  return permRank(ep.slice(0, 8));
}
// Permutation of the 4 slice edges in positions 8..11 (0..23).
function mpRank(ep) {
  return permRank([ep[8] - 8, ep[9] - 8, ep[10] - 8, ep[11] - 8]);
}
// Unrank a Lehmer-code permutation of 0..n-1.
function permUnrank(rank, n) {
  const p = new Array(n);
  const avail = [];
  for (let i = 0; i < n; i++) avail.push(i);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const idx = (rank / f) | 0;
    rank -= idx * f;
    p[i] = avail.splice(idx, 1)[0];
  }
  return p;
}
// Unrank a combination: the 4 positions of the slice edges.
function sliceUnrank(rank) {
  // Unrank the combination in reversed position space, then map back:
  // the returned positions are the actual positions of the slice edges.
  const q = new Array(4);
  let r = rank;
  for (let k = 4; k >= 1; k--) {
    let p = k - 1;
    while (Cnk(p + 1, k) <= r) p++;
    q[k - 1] = p;
    r -= Cnk(p, k);
  }
  return q.map((x) => 11 - x).sort((a, b) => a - b);
}
// Representative cubies for each coordinate (everything else solved).
function twistCubie(t) {
  const c = newCube();
  let s = 0;
  for (let i = 0; i < 7; i++) {
    c.co[i] = t % 3;
    t = (t / 3) | 0;
    s += c.co[i];
  }
  c.co[7] = (3 - (s % 3)) % 3;
  return c;
}
function flipCubie(f) {
  const c = newCube();
  let s = 0;
  for (let i = 0; i < 11; i++) {
    c.eo[i] = f & 1;
    f >>= 1;
    s += c.eo[i];
  }
  c.eo[11] = s % 2;
  return c;
}
function sliceCubie(s) {
  const c = newCube();
  const pos = sliceUnrank(s);
  const inSlice = new Set(pos);
  let u = 0;
  for (let i = 0; i < 12; i++) {
    if (inSlice.has(i)) c.ep[i] = 8 + pos.indexOf(i);
    else c.ep[i] = u++;
  }
  return c;
}
function cpCubie(p) {
  const c = newCube();
  c.cp = permUnrank(p, 8);
  return c;
}
function epCubie(p) {
  const c = newCube();
  c.ep = permUnrank(p, 8).concat([8, 9, 10, 11]);
  return c;
}
function mpCubie(p) {
  const c = newCube();
  const q = permUnrank(p, 4);
  for (let i = 0; i < 4; i++) c.ep[8 + i] = 8 + q[i];
  return c;
}

// Move tables: twistMove[t*18+m] etc., built by applying the move to the
// representative cubie and reading the coordinate back.
const TWIST_N = 2187;
const FLIP_N = 2048;
const SLICE_N = 495;
const CP_N = 40320;
const EP_N = 40320;
const MP_N = 24;
// Phase-2 moves only: U, U2, U', D, D', D2, R2, L2, F2, B2.
const G1MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
const twistMove = new Uint16Array(TWIST_N * 18);
const flipMove = new Uint16Array(FLIP_N * 18);
const sliceMove = new Uint16Array(SLICE_N * 18);
const cpMove = new Uint16Array(CP_N * 10);
const epMove = new Uint16Array(EP_N * 10);
const mpMove = new Uint8Array(MP_N * 10);
function buildMoveTables() {
  for (let t = 0; t < TWIST_N; t++) {
    const base = twistCubie(t);
    for (let m = 0; m < 18; m++) {
      const c = cloneCube(base);
      applyMove(c, m);
      twistMove[t * 18 + m] = twistOf(c.co);
    }
  }
  for (let f = 0; f < FLIP_N; f++) {
    const base = flipCubie(f);
    for (let m = 0; m < 18; m++) {
      const c = cloneCube(base);
      applyMove(c, m);
      flipMove[f * 18 + m] = flipOf(c.eo);
    }
  }
  for (let s = 0; s < SLICE_N; s++) {
    const base = sliceCubie(s);
    for (let m = 0; m < 18; m++) {
      const c = cloneCube(base);
      applyMove(c, m);
      sliceMove[s * 18 + m] = sliceOf(c.ep);
    }
  }
  for (let p = 0; p < CP_N; p++) {
    const base = cpCubie(p);
    for (let g = 0; g < 10; g++) {
      const c = cloneCube(base);
      applyMove(c, G1MOVES[g]);
      cpMove[p * 10 + g] = cpRank(c.cp);
    }
  }
  for (let p = 0; p < EP_N; p++) {
    const base = epCubie(p);
    for (let g = 0; g < 10; g++) {
      const c = cloneCube(base);
      applyMove(c, G1MOVES[g]);
      epMove[p * 10 + g] = epRank(c.ep);
    }
  }
  for (let p = 0; p < MP_N; p++) {
    const base = mpCubie(p);
    for (let g = 0; g < 10; g++) {
      const c = cloneCube(base);
      applyMove(c, G1MOVES[g]);
      mpMove[p * 10 + g] = mpRank(c.ep);
    }
  }
}

// Pruning tables: BFS depth from the solved coordinate. Each table alone is a
// lower bound on the moves still needed, so the max of them is too.
function bfsPrune(size, moveTable, nMoves) {
  const depth = new Int8Array(size).fill(-1);
  depth[0] = 0;
  const queue = new Int32Array(size);
  let head = 0;
  let tail = 0;
  queue[tail++] = 0;
  while (head < tail) {
    const v = queue[head++];
    const d = depth[v];
    const base = v * nMoves;
    for (let m = 0; m < nMoves; m++) {
      const w = moveTable[base + m];
      if (depth[w] < 0) {
        depth[w] = d + 1;
        queue[tail++] = w;
      }
    }
  }
  return depth;
}
// BFS over a PAIR of coordinates: the joint depth (moves to fix both at
// once) is a much tighter lower bound than the max of the two separate ones.
// E.g. (twist, flip) closes most of the gap between the separate max (4..7)
// and the true phase-1 distance (7..9) on the practice cubes.
function bfsPair(n1, move1, n2, move2, nMoves) {
  const N = n1 * n2;
  const depth = new Int8Array(N).fill(-1);
  depth[0] = 0;
  const queue = new Int32Array(N);
  let head = 0;
  let tail = 0;
  queue[tail++] = 0;
  while (head < tail) {
    const v = queue[head++];
    const a = (v / n2) | 0;
    const b = v % n2;
    const d = depth[v];
    const ba = a * nMoves;
    const bb = b * nMoves;
    for (let m = 0; m < nMoves; m++) {
      const w = move1[ba + m] * n2 + move2[bb + m];
      if (depth[w] < 0) {
        depth[w] = d + 1;
        queue[tail++] = w;
      }
    }
  }
  return depth;
}
let twistPrune;
let flipPrune;
let slicePrune;
let cpPrune;
let epPrune;
let mpPrune;
// Pairwise joint tables (the search's real heuristic).
let tfPrune; // (twist, flip): 2187 x 2048
let tsPrune; // (twist, slice): 2187 x 495
let fsPrune; // (flip, slice): 2048 x 495
let cpMpPrune; // (corner perm, slice perm): 40320 x 24
let epMpPrune; // (UD-edge perm, slice perm): 40320 x 24
function buildPruneTables() {
  twistPrune = bfsPrune(TWIST_N, twistMove, 18);
  flipPrune = bfsPrune(FLIP_N, flipMove, 18);
  slicePrune = bfsPrune(SLICE_N, sliceMove, 18);
  cpPrune = bfsPrune(CP_N, cpMove, 10);
  epPrune = bfsPrune(EP_N, epMove, 10);
  mpPrune = bfsPrune(MP_N, mpMove, 10);
  tfPrune = bfsPair(TWIST_N, twistMove, FLIP_N, flipMove, 18);
  tsPrune = bfsPair(TWIST_N, twistMove, SLICE_N, sliceMove, 18);
  fsPrune = bfsPair(FLIP_N, flipMove, SLICE_N, sliceMove, 18);
  cpMpPrune = bfsPair(CP_N, cpMove, MP_N, mpMove, 10);
  epMpPrune = bfsPair(EP_N, epMove, MP_N, mpMove, 10);
}
// Phase-1 lower bound from the joint tables (dominates the separate ones).
function p1H() {
  return Math.max(
    tfPrune[p1t * 2048 + p1f],
    tsPrune[p1t * 495 + p1s],
    fsPrune[p1f * 495 + p1s],
  );
}
// Phase-2 lower bound from the joint tables.
function p2H(cp, ep, mp) {
  return Math.max(cpMpPrune[cp * 24 + mp], epMpPrune[ep * 24 + mp]);
}

// ------------------------------------------------------------------ search
// Deterministic budgets: every search counts NODES, never wall-clock time,
// so two executions explore exactly the same trees and write the same bytes.
let budget = 0; // nodes left in this cube's shared pool (phase 1 + phase 2)
let p1CapLeft = 0; // nodes left of this view's phase-1 cap (a slice of the pool)
let aborted = false;

// ---- phase 1: reach G1, collecting endpoints ----
// Mutable phase-1 state: the cubie (kept so endpoints can hand their
// phase-2 coordinates over) plus its three coordinates, updated by tables.
let p1cp = [];
let p1co = [];
let p1ep = [];
let p1eo = [];
let p1t = 0;
let p1f = 0;
let p1s = 0;
let p1moves = [];
let p1endpoints = [];
let p1seen = new Set();
const P1_MAX_ENDPOINTS = 1000;
const _a8 = new Array(8);
const _b8 = new Array(8);
const _a12 = new Array(12);
const _b12 = new Array(12);
function p1Apply(m) {
  const cp = MCP[m];
  const co = MCO[m];
  const ep = MEP[m];
  const eo = MEO[m];
  for (let i = 0; i < 8; i++) {
    _a8[i] = p1cp[cp[i]];
    _b8[i] = (p1co[cp[i]] + co[i]) % 3;
  }
  for (let i = 0; i < 8; i++) {
    p1cp[i] = _a8[i];
    p1co[i] = _b8[i];
  }
  for (let i = 0; i < 12; i++) {
    _a12[i] = p1ep[ep[i]];
    _b12[i] = (p1eo[ep[i]] + eo[i]) % 2;
  }
  for (let i = 0; i < 12; i++) {
    p1ep[i] = _a12[i];
    p1eo[i] = _b12[i];
  }
  p1t = twistMove[p1t * 18 + m];
  p1f = flipMove[p1f * 18 + m];
  p1s = sliceMove[p1s * 18 + m];
}
function p1Undo(m) {
  p1Apply(INV_MOVE[m]);
}
function p1Dfs(depth, maxD, prevFace) {
  if (aborted) return;
  if (p1CapLeft <= 0 || budget <= 0) {
    aborted = true;
    return;
  }
  p1CapLeft--;
  budget--;
  const h = p1H();
  if (h === 0) {
    // In G1: record this endpoint (deduped on its phase-2 coordinates).
    const cp = cpRank(p1cp);
    const ep = epRank(p1ep);
    const mp = mpRank(p1ep);
    const key = (cp * 40320 + ep) * 24 + mp;
    if (!p1seen.has(key) && p1endpoints.length < P1_MAX_ENDPOINTS) {
      p1seen.add(key);
      p1endpoints.push({
        moves: p1moves.slice(0, depth),
        d1: depth,
        cp,
        ep,
        mp,
        h2: p2H(cp, ep, mp),
      });
    }
  }
  if (depth === maxD || depth + h > maxD) return;
  // Try moves downhill first: order by the resulting state's phase-1 bound.
  const cands = [];
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0;
    if (face === prevFace) continue;
    // Opposite faces commute: only one order (U then D, R then L, F then B).
    if (prevFace >= 0 && face === (prevFace + 3) % 6 && face < prevFace) continue;
    const t2 = twistMove[p1t * 18 + m];
    const f2 = flipMove[p1f * 18 + m];
    const s2 = sliceMove[p1s * 18 + m];
    const hm = Math.max(
      tfPrune[t2 * 2048 + f2],
      tsPrune[t2 * 495 + s2],
      fsPrune[f2 * 495 + s2],
    );
    cands.push([hm, m]);
  }
  cands.sort((a, b) => a[0] - b[0]);
  for (const [, m] of cands) {
    p1moves[depth] = m;
    p1Apply(m);
    p1Dfs(depth + 1, maxD, (m / 3) | 0);
    p1Undo(m);
    if (aborted) return;
  }
}
// Collect G1 endpoints by iterative deepening on the phase-1 depth, so the
// shallowest (most valuable) endpoints come first and the search never pays
// for a deep tree before the shallow one is exhausted.
function collectEndpoints(maxD1) {
  p1endpoints = [];
  p1seen = new Set();
  const rootH = p1H();
  for (let d1 = rootH; d1 <= maxD1; d1++) {
    if (aborted) break;
    if (p1endpoints.length >= P1_MAX_ENDPOINTS) break;
    p1Dfs(0, d1, -1);
  }
  return p1endpoints;
}

// ---- phase 2: solve inside G1 ----
let p2moves = [];
// Per-dive node cap: one bad endpoint must never eat the whole pool.
// p2CapLeft is set by phase2Best/phase2First; hitting it sets p2Capped and
// aborts only this dive (the global budget and other endpoints survive).
let p2CapLeft = 0;
let p2Capped = false;
// Depth-first search for a solution of length at most `target` from the
// phase-2 coordinates. Returns the solution length (>= 0) or -1.
function p2Dfs(cp, ep, mp, depth, target, prevFace) {
  if (aborted) return -1;
  if (budget <= 0) {
    aborted = true;
    return -1;
  }
  budget--;
  if (p2CapLeft <= 0) {
    p2Capped = true;
    return -1;
  }
  p2CapLeft--;
  const h = p2H(cp, ep, mp);
  if (h === 0) return depth;
  if (depth === target || depth + h > target) return -1;
  // Downhill first: order the G1 moves by the resulting state's bound.
  const cands = [];
  for (let g = 0; g < 10; g++) {
    const m = G1MOVES[g];
    const face = (m / 3) | 0;
    if (face === prevFace) continue;
    if (prevFace >= 0 && face === (prevFace + 3) % 6 && face < prevFace) continue;
    const cp2 = cpMove[cp * 10 + g];
    const ep2 = epMove[ep * 10 + g];
    const mp2 = mpMove[mp * 10 + g];
    const hm = Math.max(cpMpPrune[cp2 * 24 + mp2], epMpPrune[ep2 * 24 + mp2]);
    cands.push([hm, g]);
  }
  cands.sort((a, b) => a[0] - b[0]);
  for (const [, g] of cands) {
    p2moves[depth] = G1MOVES[g];
    const r = p2Dfs(
      cpMove[cp * 10 + g],
      epMove[ep * 10 + g],
      mpMove[mp * 10 + g],
      depth + 1,
      target,
      (G1MOVES[g] / 3) | 0,
    );
    if (r >= 0) return r;
    if (aborted) return -1;
  }
  return -1;
}
// First solution of length at most `limit` (a single dive, fast), or null.
// `cap` bounds the nodes this dive may spend; hitting it returns null.
function phase2First(ep, limit, cap) {
  p2CapLeft = cap ?? 1000000;
  p2Capped = false;
  const r = p2Dfs(ep.cp, ep.ep, ep.mp, 0, limit, -1);
  if (r < 0) return null;
  return p2moves.slice(0, r);
}
// Shortest solution of length at most `limit` (iterative deepening), or
// null. `cap` bounds the nodes this call may spend across all depths;
// hitting it returns null (the endpoint may still be solvable — retry it
// later with a bigger cap).
function phase2Best(ep, limit, cap) {
  p2CapLeft = cap ?? 1000000;
  p2Capped = false;
  for (let d = ep.h2; d <= limit; d++) {
    const r = p2Dfs(ep.cp, ep.ep, ep.mp, 0, d, -1);
    if (r >= 0) return p2moves.slice(0, r);
    if (aborted || p2Capped) return null;
  }
  return null;
}

// ---- one cube ----
const CUBE_NODE_BUDGET = 10000000; // nodes per cube, shared by all its views
const P1_VIEW_CAP = 400000; // phase-1 may use at most this many nodes per view
const P1_MAXD = 11; // phase-1 depth cap (retried deeper if nothing is found)
const SECURE_LIMIT = 24; // first solution may be this long at most

function solveCube(cube0) {
  let best = null; // {moves, len}
  // Views: the six rotations (every face on U) of the cube, plus its inverse
  // on the identity axis. Two-phase behaves differently on each, so a cube
  // with a bad phase 1 on one axis usually has a good one on another.
  const views = ROTATIONS.map((rot) => ({ cube: rotateCube(cube0, rot), rot }));
  views.push({ cube: inverseCube(cube0), rot: null, inv: true });
  budget = CUBE_NODE_BUDGET;
  for (const view of views) {
    if (best && best.len <= 14) break; // 14 moves already earns 1000 points
    if (budget <= 0) break;
    aborted = false;
    p1cp = view.cube.cp.slice();
    p1co = view.cube.co.slice();
    p1ep = view.cube.ep.slice();
    p1eo = view.cube.eo.slice();
    p1t = twistOf(p1co);
    p1f = flipOf(p1eo);
    p1s = sliceOf(p1ep);
    p1moves = new Array(12);
    p1CapLeft = Math.min(P1_VIEW_CAP, budget);
    const eps = collectEndpoints(P1_MAXD);
    if (eps.length === 0 && !aborted && budget > 0) {
      // No G1 state within P1_MAXD moves (rare): retry deeper once.
      p1CapLeft = Math.min(P1_VIEW_CAP, budget);
      collectEndpoints(12);
    }
    aborted = false;
    if (process.env.DEBUG_SOLVER) {
      const best0 = p1endpoints.reduce((a, e) => Math.min(a, e.d1 + e.h2), 99);
      console.error(`[dbg] view rot=${view.rot ? ROTATIONS.indexOf(view.rot) : 'inv'} endpoints=${p1endpoints.length} bestD1H2=${best0} budget=${budget}`);
    }
    p1endpoints.sort((a, b) => a.d1 + a.h2 - (b.d1 + b.h2));
    const mapBack = (moves) => {
      let out = moves;
      if (view.rot) out = unrotateMoves(out, view.rot);
      if (view.inv) out = invertMoves(out);
      return out;
    };
    // Improve in rounds with increasing per-endpoint caps. The pair-table
    // bound h2 is a weak lower bound: endpoints with small h2 are often
    // far from it (true distance 17+), while endpoints with larger h2 are
    // usually close to it. A cheap first pass (20k nodes/endpoint) finds
    // the honest endpoints for ~260 nodes each; bad ones hit the cap and
    // are retried with a bigger cap only in later rounds. phase2Best
    // (iterative deepening from h2) is used throughout: a single DFS to a
    // loose limit explodes, but deepening from a tight target prunes hard.
    const caps = [5000, 50000, 500000];
    for (let ci = 0; ci < caps.length; ci++) {
      if (aborted || budget <= 0) break;
      if (best && best.len <= 14) break;
      let improvedRound = false;
      for (const e of p1endpoints) {
        if (aborted || budget <= 0) break;
        if (best && best.len <= 14) break;
        if (best && e.d1 + e.h2 >= best.len) continue;
        const limit = (best ? best.len - 1 : SECURE_LIMIT) - e.d1;
        if (limit < e.h2) continue;
        const sol = phase2Best(e, limit, caps[ci]);
        if (sol) {
          const out = mapBack(e.moves.concat(sol));
          if (!best || out.length < best.len) {
            best = { moves: out, len: out.length };
            improvedRound = true;
          }
        }
      }
      // A big-cap round that improves nothing means this view is spent.
      if (best && !improvedRound && ci >= 1) break;
    }
    if (process.env.DEBUG_SOLVER)
      console.error(`[dbg] view rot=${view.rot ? ROTATIONS.indexOf(view.rot) : 'inv'} best=${best ? best.len : 'none'} budget=${budget} aborted=${aborted}`);
  }
  if (process.env.DEBUG_SOLVER)
    console.error(`[dbg] cube best=${best ? best.len : 'none'}`);
  return best;
}

// --------------------------------------------------------------------- main
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

buildMoveTables();
buildPruneTables();

for (const id of readdirSync(I).sort()) {
  const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  const cube = fromFacelets(facelets);
  if (cube === null) throw new Error(`${id}/cube.txt names no cube`);
  const best = solveCube(cube);
  const moves = best ? best.moves : [];
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
}
