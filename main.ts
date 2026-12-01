// main.ts — Rubik's Cube solver v2 (fresh implementation, this session).
//
// Goal: shortest solutions in the half-turn metric for 16-18 move scrambles,
// inside a fixed deterministic node budget (never the wall clock, so two
// executions write identical bytes).
//
// Method (min2phase-style two-phase, strengthened):
//   * Phase 1 enumerates G1 endpoints (oriented corners/edges, slice edges
//     in the middle slice) by iterative deepening on phase-1 depth, guided
//     by pairwise joint pruning tables (twist-flip, twist-slice, flip-slice).
//   * Phase 2 prices each endpoint exactly: iterative deepening with
//     pairwise pruning (corner/slice-perm, edge/slice-perm) plus a
//     meet-in-the-middle table of every G1 state within 8 moves of solved,
//     built at startup in a typed-array hash table. The MITM table makes
//     exact pricing (and proving an endpoint cannot beat the incumbent)
//     cheap, so tens of thousands of endpoints can be priced per cube.
//   * Twelve views (six whole-cube rotations x cube/inverse) are probed
//     shallowly first; deeper enumeration follows the most promising views.
//     An endpoint is only priced when depth + phase2-bound beats the
//     incumbent, and enumeration stops when phase-1 depth alone can no
//     longer lead to a better total.
// All lookup tables are computed at startup by BFS; nothing is shipped.
//
// Input:  /input/<id>/cube.txt   (54-letter facelet string, Kociemba order)
// Output: /output/<id>/solution.txt
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ------------------------------------------------------------ cube basics
// Faces U R F D L B = 0..5. Move m = face*3 + power, power 0/1/2 =
// quarter / half / counter-quarter turn (1, 2, 3 quarter turns).
const QCP = [
  [3, 0, 1, 2, 4, 5, 6, 7],
  [4, 1, 2, 0, 7, 5, 6, 3],
  [1, 5, 2, 3, 0, 4, 6, 7],
  [0, 1, 2, 3, 5, 6, 7, 4],
  [0, 2, 6, 3, 4, 1, 5, 7],
  [0, 1, 3, 7, 4, 5, 2, 6],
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
function compose(A, B) {
  const cp = new Array(8);
  const co = new Array(8);
  const ep = new Array(12);
  const eo = new Array(12);
  for (let i = 0; i < 8; i++) {
    cp[i] = A.cp[B.cp[i]];
    co[i] = (A.co[B.cp[i]] + B.co[i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    ep[i] = A.ep[B.ep[i]];
    eo[i] = (A.eo[B.ep[i]] + B.eo[i]) % 2;
  }
  return { cp, co, ep, eo };
}
const ID = {
  cp: [0, 1, 2, 3, 4, 5, 6, 7],
  co: [0, 0, 0, 0, 0, 0, 0, 0],
  ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
  eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
};
const MCP = new Array(18);
const MCO = new Array(18);
const MEP = new Array(18);
const MEO = new Array(18);
for (let f = 0; f < 6; f++) {
  const q = { cp: QCP[f], co: QCO[f], ep: QEP[f], eo: QEO[f] };
  let cur = { cp: ID.cp.slice(), co: ID.co.slice(), ep: ID.ep.slice(), eo: ID.eo.slice() };
  for (let p = 0; p < 3; p++) {
    cur = compose(cur, q);
    MCP[f * 3 + p] = cur.cp;
    MCO[f * 3 + p] = cur.co;
    MEP[f * 3 + p] = cur.ep;
    MEO[f * 3 + p] = cur.eo;
  }
}
const INV = new Array(18);
for (let m = 0; m < 18; m++) INV[m] = ((m / 3) | 0) * 3 + (2 - (m % 3));
function applyTo(c, m) {
  const cp = MCP[m];
  const co = MCO[m];
  const ep = MEP[m];
  const eo = MEO[m];
  const ncp = new Array(8);
  const nco = new Array(8);
  const nep = new Array(12);
  const neo = new Array(12);
  for (let i = 0; i < 8; i++) {
    ncp[i] = c.cp[cp[i]];
    nco[i] = (c.co[cp[i]] + co[i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    nep[i] = c.ep[ep[i]];
    neo[i] = (c.eo[ep[i]] + eo[i]) % 2;
  }
  c.cp = ncp;
  c.co = nco;
  c.ep = nep;
  c.eo = neo;
}
function clone(c) {
  return { cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() };
}
function inverseOf(c) {
  const inv = clone(ID);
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
function invertSeq(moves) {
  const out = new Array(moves.length);
  for (let i = 0; i < moves.length; i++) out[moves.length - 1 - i] = INV[moves[i]];
  return out;
}
const FACES = 'URFDLB';
const CFACE = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EFACE = [
  [5, 10], [7, 19], [3, 37], [1, 46],
  [32, 16], [28, 25], [30, 43], [34, 52],
  [23, 12], [21, 41], [50, 39], [48, 14],
];
const CCOL = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const ECOL = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
function parseFacelets(s) {
  if (!/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = clone(ID);
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    let o = 0;
    while (o < 3 && s[CFACE[i][o]] !== 'U' && s[CFACE[i][o]] !== 'D') o++;
    if (o === 3) return null;
    const j = CCOL.findIndex(
      (cc) => cc[0] === s[CFACE[i][o]] && cc[1] === s[CFACE[i][(o + 1) % 3]] && cc[2] === s[CFACE[i][(o + 2) % 3]],
    );
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    c.cp[i] = j;
    c.co[i] = o;
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const a = s[EFACE[i][0]];
    const b = s[EFACE[i][1]];
    let j = ECOL.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) {
      j = ECOL.findIndex((ec) => ec[0] === b && ec[1] === a);
      o = 1;
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j;
    c.eo[i] = o;
  }
  return toFacelets(c) === s ? c : null;
}
function toFacelets(c) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++)
    for (let n = 0; n < 3; n++) out[CFACE[i][(n + c.co[i]) % 3]] = CCOL[c.cp[i]][n];
  for (let i = 0; i < 12; i++)
    for (let n = 0; n < 2; n++) out[EFACE[i][(n + c.eo[i]) % 2]] = ECOL[c.ep[i]][n];
  return out.join('');
}
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// Whole-cube rotations (3x3 matrices on facelet geometry, colours relabelled
// by the face permutation so solved maps to solved: an automorphism).
function geom(face, row, col) {
  switch (face) {
    case 0: return [col - 1, 1, row - 1, 0, 1, 0];
    case 1: return [1, 1 - row, 1 - col, 1, 0, 0];
    case 2: return [col - 1, 1 - row, 1, 0, 0, 1];
    case 3: return [col - 1, -1, 1 - row, 0, -1, 0];
    case 4: return [-1, 1 - row, col - 1, -1, 0, 0];
    default: return [1 - col, 1 - row, -1, 0, 0, -1];
  }
}
const NORMALS = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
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
function buildRotation(M) {
  const byKey = new Map();
  for (let face = 0; face < 6; face++)
    for (let row = 0; row < 3; row++)
      for (let col = 0; col < 3; col++)
        byKey.set(geom(face, row, col).join(','), face * 9 + row * 3 + col);
  const perm = new Array(54);
  for (let j = 0; j < 54; j++) {
    const g = geom((j / 9) | 0, ((j % 9) / 3) | 0, j % 3);
    const p2 = matVec(M, [g[0], g[1], g[2]]);
    const n2 = matVec(M, [g[3], g[4], g[5]]);
    perm[byKey.get([...p2, ...n2].join(','))] = j;
  }
  const facePerm = new Array(6);
  const invFacePerm = new Array(6);
  for (let f = 0; f < 6; f++) {
    const n2 = matVec(M, NORMALS[f]);
    const f2 = NORMALS.findIndex((n) => n[0] === n2[0] && n[1] === n2[1] && n[2] === n2[2]);
    facePerm[f] = f2;
    invFacePerm[f2] = f;
  }
  return { perm, facePerm, invFacePerm };
}
const RX = [[1, 0, 0], [0, 0, -1], [0, 1, 0]];
const RZ = [[0, -1, 0], [1, 0, 0], [0, 0, 1]];
const RI = [[1, 0, 0], [0, 1, 0], [0, 0, 1]];
const ROTS = [
  buildRotation(RI),
  buildRotation(RX),
  buildRotation(matMul(RX, RX)),
  buildRotation(matMul(matMul(RX, RX), RX)),
  buildRotation(RZ),
  buildRotation(matMul(matMul(RZ, RZ), RZ)),
];
function rotated(c, rot) {
  const s = toFacelets(c);
  const out = new Array(54);
  for (let i = 0; i < 54; i++) out[i] = FACES[rot.facePerm[FACES.indexOf(s[rot.perm[i]])]];
  return parseFacelets(out.join(''));
}

// ------------------------------------------------------------- coordinates
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const POP = new Uint8Array(256);
for (let i = 1; i < 256; i++) POP[i] = POP[i >> 1] + (i & 1);
function cnk(n, k) {
  if (k < 0 || k > n) return 0;
  let r = 1;
  for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1);
  return r;
}
function twistOf(co) {
  let t = 0;
  for (let i = 6; i >= 0; i--) t = t * 3 + co[i];
  return t;
}
function flipOf(eo) {
  let f = 0;
  for (let i = 10; i >= 0; i--) f = (f << 1) | eo[i];
  return f;
}
// Slice rank on reversed positions, so 0 = slice edges in the middle layer.
function sliceOf(ep) {
  const pos = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) pos.push(11 - i);
  pos.sort((a, b) => a - b);
  return cnk(pos[0], 1) + cnk(pos[1], 2) + cnk(pos[2], 3) + cnk(pos[3], 4);
}
// Lehmer rank of the 8 values p[off..off+7] (a permutation of 0..7).
function rank8(p, off) {
  let avail = 255;
  let r = 0;
  for (let i = 0; i < 8; i++) {
    const v = p[off + i];
    r += POP[avail & ((1 << v) - 1)] * FACT[7 - i];
    avail &= ~(1 << v);
  }
  return r;
}
function rank4(p, off) {
  let avail = 15;
  let r = 0;
  for (let i = 0; i < 4; i++) {
    const v = p[off + i];
    r += POP[avail & ((1 << v) - 1)] * FACT[3 - i];
    avail &= ~(1 << v);
  }
  return r;
}
function permUnrank(rank, n) {
  const avail = [];
  for (let i = 0; i < n; i++) avail.push(i);
  const p = new Array(n);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const idx = (rank / f) | 0;
    rank -= idx * f;
    p[i] = avail.splice(idx, 1)[0];
  }
  return p;
}
function sliceUnrank(rank) {
  const q = new Array(4);
  let r = rank;
  for (let k = 4; k >= 1; k--) {
    let p = k - 1;
    while (cnk(p + 1, k) <= r) p++;
    q[k - 1] = p;
    r -= cnk(p, k);
  }
  return q.map((x) => 11 - x).sort((a, b) => a - b);
}
function twistCubie(t) {
  const c = clone(ID);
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
  const c = clone(ID);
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
  const c = clone(ID);
  const pos = sliceUnrank(s);
  const inS = new Set(pos);
  let u = 0;
  for (let i = 0; i < 12; i++) c.ep[i] = inS.has(i) ? 8 + pos.indexOf(i) : u++;
  return c;
}
function cpCubie(p) {
  const c = clone(ID);
  c.cp = permUnrank(p, 8);
  return c;
}
function epCubie(p) {
  const c = clone(ID);
  c.ep = permUnrank(p, 8).concat([8, 9, 10, 11]);
  return c;
}
function mpCubie(p) {
  const c = clone(ID);
  const q = permUnrank(p, 4);
  for (let i = 0; i < 4; i++) c.ep[8 + i] = 8 + q[i];
  return c;
}
const TW_N = 2187;
const FL_N = 2048;
const SL_N = 495;
const CP_N = 40320;
const EP_N = 40320;
const MP_N = 24;
const G1M = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
const G1FACE = G1M.map((m) => (m / 3) | 0);
const IS_G1 = new Array(18).fill(false);
for (const m of G1M) IS_G1[m] = true;
const FACE_OF = new Int8Array(18);
for (let m = 0; m < 18; m++) FACE_OF[m] = (m / 3) | 0;
const OPPOSITE = [3, 4, 5, 0, 1, 2];
const twMv = new Uint16Array(TW_N * 18);
const flMv = new Uint16Array(FL_N * 18);
const slMv = new Uint16Array(SL_N * 18);
const cpMv = new Uint16Array(CP_N * 10);
const epMv = new Uint16Array(EP_N * 10);
const mpMv = new Uint8Array(MP_N * 10);
function buildMoveTables() {
  for (let t = 0; t < TW_N; t++) {
    const base = twistCubie(t);
    for (let m = 0; m < 18; m++) {
      const c = clone(base);
      applyTo(c, m);
      twMv[t * 18 + m] = twistOf(c.co);
    }
  }
  for (let f = 0; f < FL_N; f++) {
    const base = flipCubie(f);
    for (let m = 0; m < 18; m++) {
      const c = clone(base);
      applyTo(c, m);
      flMv[f * 18 + m] = flipOf(c.eo);
    }
  }
  for (let s = 0; s < SL_N; s++) {
    const base = sliceCubie(s);
    for (let m = 0; m < 18; m++) {
      const c = clone(base);
      applyTo(c, m);
      slMv[s * 18 + m] = sliceOf(c.ep);
    }
  }
  for (let p = 0; p < CP_N; p++) {
    const base = cpCubie(p);
    for (let g = 0; g < 10; g++) {
      const c = clone(base);
      applyTo(c, G1M[g]);
      cpMv[p * 10 + g] = rank8(c.cp, 0);
    }
  }
  for (let p = 0; p < EP_N; p++) {
    const base = epCubie(p);
    for (let g = 0; g < 10; g++) {
      const c = clone(base);
      applyTo(c, G1M[g]);
      epMv[p * 10 + g] = rank8(c.ep, 0);
    }
  }
  for (let p = 0; p < MP_N; p++) {
    const base = mpCubie(p);
    for (let g = 0; g < 10; g++) {
      const c = clone(base);
      applyTo(c, G1M[g]);
      const q = [c.ep[8] - 8, c.ep[9] - 8, c.ep[10] - 8, c.ep[11] - 8];
      mpMv[p * 10 + g] = rank4(q, 0);
    }
  }
}
function bfsPair(n1, mv1, n2, mv2, nMv) {
  const N = n1 * n2;
  const depth = new Int8Array(N).fill(-1);
  depth[0] = 0;
  const q = new Int32Array(N);
  let head = 0;
  let tail = 0;
  q[tail++] = 0;
  while (head < tail) {
    const v = q[head++];
    const a = (v / n2) | 0;
    const b = v % n2;
    const d = depth[v] + 1;
    const ba = a * nMv;
    const bb = b * nMv;
    for (let m = 0; m < nMv; m++) {
      const w = mv1[ba + m] * n2 + mv2[bb + m];
      if (depth[w] < 0) {
        depth[w] = d;
        q[tail++] = w;
      }
    }
  }
  return depth;
}
let tfP;
let tsP;
let fsP;
let cpMpP;
let epMpP;
function buildPruneTables() {
  tfP = bfsPair(TW_N, twMv, FL_N, flMv, 18);
  tsP = bfsPair(TW_N, twMv, SL_N, slMv, 18);
  fsP = bfsPair(FL_N, flMv, SL_N, slMv, 18);
  cpMpP = bfsPair(CP_N, cpMv, MP_N, mpMv, 10);
  epMpP = bfsPair(EP_N, epMv, MP_N, mpMv, 10);
}
const h1Of = (t, f, s) => Math.max(tfP[t * 2048 + f], tsP[t * 495 + s], fsP[f * 495 + s]);
const h2Of = (cp, ep, mp) => Math.max(cpMpP[cp * 24 + mp], epMpP[ep * 24 + mp]);

// ------------------------------------------- G1 meet-in-the-middle table
// Open-addressing hash (typed arrays) from G1 state key to a packed shortest
// move sequence from solved (base-11 digits of G1 move index+1, with length).
const MITM_D = 8;
const MITM_CAP = 1 << 23;
const MITM_MASK = MITM_CAP - 1;
const mitmKeys = new Float64Array(MITM_CAP); // key+1, 0 = empty
const mitmCodes = new Int32Array(MITM_CAP); // base-11 move code (fits int32)
const mitmLens = new Uint8Array(MITM_CAP);
let mitmSize = 0;
function mitmHash(cpEp, mp) {
  return (Math.imul(cpEp, 2654435761) ^ Math.imul(mp + 1, 2246822519)) & MITM_MASK;
}
// Returns code*16+len as an exact JS number, or -1 when absent.
function mitmGet(cp, ep, mp) {
  const cpEp = cp * 40320 + ep;
  const key = cpEp * 24 + mp + 1;
  let i = mitmHash(cpEp, mp);
  for (;;) {
    const k = mitmKeys[i];
    if (k === 0) return -1;
    if (k === key) return mitmCodes[i] * 16 + mitmLens[i];
    i = (i + 1) & MITM_MASK;
  }
}
function mitmPut(cp, ep, mp, code, len) {
  const cpEp = cp * 40320 + ep;
  const key = cpEp * 24 + mp + 1;
  let i = mitmHash(cpEp, mp);
  for (;;) {
    const k = mitmKeys[i];
    if (k === 0) {
      mitmKeys[i] = key;
      mitmCodes[i] = code;
      mitmLens[i] = len;
      mitmSize++;
      return true;
    }
    if (k === key) return false;
    i = (i + 1) & MITM_MASK;
  }
}
function buildMitm() {
  mitmPut(0, 0, 0, 1, 0);
  let fCp = new Int32Array(1024);
  let fEp = new Int32Array(1024);
  let fMp = new Int32Array(1024);
  let fCode = new Int32Array(1024);
  let fN = 1;
  fCp[0] = 0;
  fEp[0] = 0;
  fMp[0] = 0;
  fCode[0] = 1;
  for (let d = 1; d <= MITM_D; d++) {
    let nCap = Math.max(1024, fN * 8);
    let nCp = new Int32Array(nCap);
    let nEp = new Int32Array(nCap);
    let nMp = new Int32Array(nCap);
    let nCode = new Int32Array(nCap);
    let nN = 0;
    for (let i = 0; i < fN; i++) {
      const cp = fCp[i];
      const ep = fEp[i];
      const mp = fMp[i];
      const code = fCode[i];
      const lastFace = d === 1 ? -1 : G1FACE[(code % 11) - 1];
      for (let g = 0; g < 10; g++) {
        const face = G1FACE[g];
        if (face === lastFace) continue;
        if (lastFace >= 0 && face === (lastFace + 3) % 6 && face < lastFace) continue;
        const cp2 = cpMv[cp * 10 + g];
        const ep2 = epMv[ep * 10 + g];
        const mp2 = mpMv[mp * 10 + g];
        const code2 = code * 11 + (g + 1);
        if (!mitmPut(cp2, ep2, mp2, code2, d)) continue;
        if (nN === nCap) {
          const grow = (a) => {
            const b = new Int32Array(nCap * 2);
            b.set(a);
            return b;
          };
          nCp = grow(nCp);
          nEp = grow(nEp);
          nMp = grow(nMp);
          nCode = grow(nCode);
          nCap *= 2;
        }
        nCp[nN] = cp2;
        nEp[nN] = ep2;
        nMp[nN] = mp2;
        nCode[nN] = code2;
        nN++;
      }
    }
    fCp = nCp;
    fEp = nEp;
    fMp = nMp;
    fCode = nCode;
    fN = nN;
  }
}
function mitmTail(packed) {
  let code = (packed / 16) | 0;
  const gs = [];
  while (code > 1) {
    gs.push((code % 11) - 1);
    code = (code / 11) | 0;
  }
  const tail = [];
  for (let i = 0; i < gs.length; i++) tail.push(INV[G1M[gs[i]]]);
  return tail; // gs is reverse order already: state -> solved
}

// ---------------------------------------------------------------- search
let nodesLeft = 0;
let collectCapLeft = 0;
let priceCapLeft = 0;
let collectAborted = false;
let priceAborted = false;
let bestMoves = null;
let bestLen = 99;
let curView = null;
// Merge adjacent same-face moves (phase boundaries can create them).
function mergeMoves(moves) {
  const st = [];
  for (const m of moves) {
    const face = (m / 3) | 0;
    const turns = (m % 3) + 1;
    if (st.length && ((st[st.length - 1] / 3) | 0) === face) {
      const t = ((st[st.length - 1] % 3) + 1 + turns) % 4;
      if (t === 0) st.pop();
      else st[st.length - 1] = face * 3 + (t - 1);
    } else st.push(m);
  }
  return st;
}
function recordBest(viewMoves) {
  let out = mergeMoves(viewMoves);
  if (curView.inv) out = invertSeq(out);
  if (curView.rot) out = out.map((m) => curView.rot.invFacePerm[(m / 3) | 0] * 3 + (m % 3));
  out = mergeMoves(out);
  if (out.length < bestLen) {
    bestLen = out.length;
    bestMoves = out;
  }
}
// Phase-2 exact pricing with MITM finish.
let p2Path = [];
let p2Found = null;
const p2CandG = [];
const p2CandH = [];
for (let i = 0; i < 32; i++) {
  p2CandG.push(new Int8Array(10));
  p2CandH.push(new Int8Array(10));
}
function p2Dfs(cp, ep, mp, depth, target, prevFace) {
  if (p2Found) return;
  if (nodesLeft <= 0 || priceCapLeft <= 0) {
    priceAborted = true;
    return;
  }
  nodesLeft--;
  priceCapLeft--;
  const packed = mitmGet(cp, ep, mp);
  if (packed >= 0 && packed % 16 <= target - depth) {
    p2Found = p2Path.slice(0, depth).concat(mitmTail(packed));
    return;
  }
  if (depth >= target || target - depth <= MITM_D) return;
  if (depth + h2Of(cp, ep, mp) > target) return;
  const cG = p2CandG[depth];
  const cH = p2CandH[depth];
  let n = 0;
  for (let g = 0; g < 10; g++) {
    const face = G1FACE[g];
    if (face === prevFace) continue;
    if (prevFace >= 0 && face === (prevFace + 3) % 6 && face < prevFace) continue;
    cG[n] = g;
    cH[n] = h2Of(cpMv[cp * 10 + g], epMv[ep * 10 + g], mpMv[mp * 10 + g]);
    n++;
  }
  for (let a = 1; a < n; a++) {
    const hm = cH[a];
    const gm = cG[a];
    let b = a - 1;
    while (b >= 0 && cH[b] > hm) {
      cH[b + 1] = cH[b];
      cG[b + 1] = cG[b];
      b--;
    }
    cH[b + 1] = hm;
    cG[b + 1] = gm;
  }
  for (let i = 0; i < n; i++) {
    const g = cG[i];
    p2Path[depth] = G1M[g];
    p2Dfs(cpMv[cp * 10 + g], epMv[ep * 10 + g], mpMv[mp * 10 + g], depth + 1, target, G1FACE[g]);
    if (p2Found || priceAborted) return;
  }
}
// Bounded phase-2 search: iterative deepening over the last few targets
// up to limit (MITM finish can return a shorter solution). Sufficient for
// improvement pricing and cheaper than proving the exact distance.
function p2Bounded(cp, ep, mp, limit) {
  const h = h2Of(cp, ep, mp);
  if (h > limit) return null;
  for (let target = Math.max(h, limit - 3); target <= limit; target++) {
    p2Found = null;
    p2Path = new Array(target);
    p2Dfs(cp, ep, mp, 0, target, -1);
    if (p2Found) return p2Found;
    if (priceAborted) return null;
  }
  return null;
}
// Phase-1 search state: coordinates only (cubie state is rebuilt from the
// move sequence when a G1 endpoint is reached).
let sT = 0;
let sF = 0;
let sS = 0;
let sMoves = [];
let curCube = null;
function setViewState(cube) {
  curCube = cube;
  sT = twistOf(cube.co);
  sF = flipOf(cube.eo);
  sS = sliceOf(cube.ep);
  sMoves = new Array(24);
}
const mpTmp = [0, 0, 0, 0];
function endpointCoords(depth) {
  const c = clone(curCube);
  for (let i = 0; i < depth; i++) applyTo(c, sMoves[i]);
  mpTmp[0] = c.ep[8] - 8;
  mpTmp[1] = c.ep[9] - 8;
  mpTmp[2] = c.ep[10] - 8;
  mpTmp[3] = c.ep[11] - 8;
  return { cp: rank8(c.cp, 0), ep: rank8(c.ep, 0), mp: rank4(mpTmp, 0) };
}
const p1CandM = [];
const p1CandH = [];
for (let i = 0; i < 24; i++) {
  p1CandM.push(new Int8Array(18));
  p1CandH.push(new Int8Array(18));
}
let collectSeen = new Map();
let viewLb = 99;
// Resumable iterative phase-1 DFS. Frames are pooled by depth (the stack
// is at most maxD1+1 deep) and live in the view progress, so a later pass
// continues exactly where the node slice ran out instead of re-walking.
const tmpCpA = new Int8Array(8);
const tmpCpB = new Int8Array(8);
const tmpEpA = new Int8Array(12);
const tmpEpB = new Int8Array(12);
function priceEndpoint(fr) {
  const depth = fr.depth;
  // Endpoint cubie by applying the stack moves to the view cube (buffers).
  let cpA = tmpCpA;
  let cpB = tmpCpB;
  let epA = tmpEpA;
  let epB = tmpEpB;
  for (let i = 0; i < 8; i++) cpA[i] = curCube.cp[i];
  for (let i = 0; i < 12; i++) epA[i] = curCube.ep[i];
  for (let k = 0; k < depth; k++) {
    const mcp = MCP[sMoves[k]];
    const mep = MEP[sMoves[k]];
    for (let i = 0; i < 8; i++) cpB[i] = cpA[mcp[i]];
    for (let i = 0; i < 12; i++) epB[i] = epA[mep[i]];
    const t1 = cpA;
    cpA = cpB;
    cpB = t1;
    const t2 = epA;
    epA = epB;
    epB = t2;
  }
  mpTmp[0] = epA[8] - 8;
  mpTmp[1] = epA[9] - 8;
  mpTmp[2] = epA[10] - 8;
  mpTmp[3] = epA[11] - 8;
  const cp = rank8(cpA, 0);
  const ep = rank8(epA, 0);
  const mp = rank4(mpTmp, 0);
  const key = (cp * 40320 + ep) * 24 + mp;
  const prev = collectSeen.get(key);
  if (prev !== undefined && depth >= prev) return;
  collectSeen.set(key, depth);
  const packed = mitmGet(cp, ep, mp);
  const eh2 = packed >= 0 ? packed % 16 : Math.max(h2Of(cp, ep, mp), MITM_D + 1);
  if (depth + eh2 < viewLb) viewLb = depth + eh2;
  if (depth + eh2 < bestLen) {
    priceCapLeft = PRICE_CAP;
    priceAborted = false;
    const sol = p2Bounded(cp, ep, mp, Math.min(bestLen - 1 - depth, 20));
    if (sol) recordBest(sMoves.slice(0, depth).concat(sol));
  }
}
function makeFrames() {
  const frames = [];
  for (let i = 0; i < 20; i++) {
    frames.push({
      depth: 0, prevFace: -1, move: -1, t: 0, f: 0, s: 0, entered: false,
      candM: new Int8Array(18), candH: new Int8Array(18), n: 0, hh: 0, i: 0,
      cp: new Int8Array(8), ep: new Int8Array(12),
    });
  }
  return frames;
}
function collectRun(progress, maxD1) {
  collectAborted = false;
  if (!progress.frames) progress.frames = makeFrames();
  const frames = progress.frames;
  if (progress.stackD !== maxD1 || !progress.stackLen) {
    const root = frames[0];
    root.depth = 0;
    root.prevFace = -1;
    root.move = -1;
    root.t = sT;
    root.f = sF;
    root.s = sS;
    root.entered = false;
    root.n = 0;
    root.hh = 0;
    root.i = 0;
    for (let i = 0; i < 8; i++) root.cp[i] = curCube.cp[i];
    for (let i = 0; i < 12; i++) root.ep[i] = curCube.ep[i];
    progress.stackLen = 1;
    progress.stackD = maxD1;
  }
  while (progress.stackLen > 0) {
    if (nodesLeft <= 0 || collectCapLeft <= 0) {
      collectAborted = true;
      return;
    }
    const fr = frames[progress.stackLen - 1];
    if (!fr.entered) {
      fr.entered = true;
      nodesLeft--;
      collectCapLeft--;
      const h = h1Of(fr.t, fr.f, fr.s);
      if (fr.depth + h < bestLen) {
        if (h === 0) {
          for (let k = 1; k < progress.stackLen; k++) sMoves[k - 1] = frames[k].move;
          priceEndpoint(fr);
        }
        if (fr.depth < maxD1 && fr.depth + h <= maxD1) {
          let n = 0;
          for (let m = 0; m < 18; m++) {
            const face = FACE_OF[m];
            if (face === fr.prevFace) continue;
            if (fr.prevFace >= 0 && face === OPPOSITE[fr.prevFace] && face < fr.prevFace) continue;
            // In G1, G1 moves only reach endpoints dominated by pricing
            // this one exactly; only boundary-crossing moves lead further.
            if (h === 0 && IS_G1[m]) continue;
            fr.candM[n] = m;
            fr.candH[n] = h1Of(twMv[fr.t * 18 + m], flMv[fr.f * 18 + m], slMv[fr.s * 18 + m]);
            n++;
          }
          // Insertion sort candidates by child h (n <= 18).
          for (let a = 1; a < n; a++) {
            const hm = fr.candH[a];
            const mm = fr.candM[a];
            let b = a - 1;
            while (b >= 0 && fr.candH[b] > hm) {
              fr.candH[b + 1] = fr.candH[b];
              fr.candM[b + 1] = fr.candM[b];
              b--;
            }
            fr.candH[b + 1] = hm;
            fr.candM[b + 1] = mm;
          }
          fr.n = n;
        }
      }
      if (fr.n === 0) {
        progress.stackLen--;
        continue;
      }
    }
    // Advance to the next child (candidates sorted by child h).
    if (fr.i < fr.n) {
      const m = fr.candM[fr.i++];
      const ch = frames[progress.stackLen];
      ch.depth = fr.depth + 1;
      ch.prevFace = (m / 3) | 0;
      ch.move = m;
      ch.t = twMv[fr.t * 18 + m];
      ch.f = flMv[fr.f * 18 + m];
      ch.s = slMv[fr.s * 18 + m];
      ch.entered = false;
      ch.n = 0;
      ch.i = 0;
      progress.stackLen++;
    } else {
      progress.stackLen--;
    }
  }
}
// Enumerate one view by iterative deepening on phase-1 depth; endpoints
// are priced inline as the DFS reaches them. Returns the view lower bound
// (min d1+effH2 seen) or 99.
function enumerateView(view, progress, dTo, baseCap, stopAt) {
  curView = view;
  setViewState(view.cube);
  const rootH = h1Of(sT, sF, sS);
  viewLb = progress.lb;
  const dStart = Math.max(rootH, progress.doneD + 1);
  for (let d = dStart; d <= dTo; d++) {
    if (nodesLeft <= 0) break;
    if (d + 4 >= bestLen && d > rootH + 1) break;
    collectCapLeft = nodesLeft;
    const seenBefore = collectSeen.size;
    collectRun(progress, d);
    if (viewLb < progress.lb) progress.lb = viewLb;
    if (DEBUG) console.error(`[v2] enum d=${d} new=${collectSeen.size - seenBefore} aborted=${collectAborted} best=${bestLen} nodesLeft=${nodesLeft}`);
    if (collectAborted) break;
    progress.doneD = d;
    if (bestLen <= stopAt) break;
  }
  return progress.lb;
}
function verifies(cube0, moves) {
  if (!moves) return false;
  const c = clone(cube0);
  for (const m of moves) applyTo(c, m);
  return (
    c.cp.every((v, i) => v === i) &&
    c.co.every((v) => v === 0) &&
    c.ep.every((v, i) => v === i) &&
    c.eo.every((v) => v === 0)
  );
}
function makeState(cube0) {
  const views = [];
  for (const rot of ROTS) {
    const rc = rotated(cube0, rot);
    views.push({ cube: rc, rot, inv: false });
    views.push({ cube: inverseOf(rc), rot, inv: true });
  }
  return {
    cube0,
    views,
    probes: null,
    seen: views.map(() => new Map()),
    progress: views.map(() => ({ doneD: -1, capMult: 1, lb: 99 })),
    bestMoves: null,
    bestLen: 99,
  };
}
// One solving pass over a cube state with a node allowance. Later passes
// resume with the same endpoint memory and a deeper phase-1 limit.
function solvePass(state, allowance, dToDeep, stopAt) {
  bestMoves = state.bestMoves;
  bestLen = state.bestLen;
  nodesLeft = allowance;
  if (!state.probes) {
    const probes = [];
    for (let vi = 0; vi < state.views.length; vi++) {
      if (nodesLeft <= 0 || bestLen <= stopAt) break;
      const view = state.views[vi];
      collectSeen = state.seen[vi];
      setViewState(view.cube);
      const rootH = h1Of(sT, sF, sS);
      const lb = enumerateView(view, state.progress[vi], rootH + 2, PROBE_CAP, stopAt);
      probes.push({ view, vi, lb, rootH });
    }
    probes.sort((a, b) => a.lb - b.lb || a.rootH - b.rootH || a.vi - b.vi);
    state.probes = probes;
  }
  state.probes.sort(
    (a, b) => state.progress[a.vi].lb - state.progress[b.vi].lb || a.rootH - b.rootH || a.vi - b.vi,
  );
  for (let pi = 0; pi < state.probes.length; pi++) {
    if (nodesLeft <= 0 || bestLen <= stopAt) break;
    const { view, vi } = state.probes[pi];
    collectSeen = state.seen[vi];
    const dTo = dToDeep;
    // Per-view slice of the remaining allowance (top views weigh double),
    // so one view cannot starve the others.
    let totalWeight = 0;
    for (let pj = pi; pj < state.probes.length; pj++) totalWeight += pj < 4 ? 3 : 1;
    const weight = pi < 4 ? 3 : 1;
    const slice = Math.max(8000000, Math.floor((nodesLeft * weight) / totalWeight));
    const saved = nodesLeft;
    nodesLeft = Math.min(slice, saved);
    enumerateView(view, state.progress[vi], dTo, pi < 4 ? DEEP_CAP : MID_CAP, stopAt);
    const used = Math.min(slice, saved) - nodesLeft;
    nodesLeft = saved - used;
  }
  if (!verifies(state.cube0, bestMoves)) {
    bestMoves = null;
    bestLen = 99;
    for (let vi = 0; vi < state.views.length; vi++) {
      collectSeen = state.seen[vi];
      nodesLeft = Math.max(nodesLeft, 3000000);
      enumerateView(state.views[vi], state.progress[vi], 12, 1500000, 15);
      if (verifies(state.cube0, bestMoves)) break;
      bestMoves = null;
      bestLen = 99;
    }
  }
  state.bestMoves = bestMoves;
  state.bestLen = bestLen;
  return allowance - nodesLeft;
}
const DEBUG = !!process.env.DEBUG_SOLVER;
const TOTAL_POOL = 240000000;
const PASS1_ALLOWANCE = 18000000;
const PASS2_ALLOWANCE = 35000000;
const PROBE_CAP = 60000;
const DEEP_CAP = 400000;
const MID_CAP = 150000;
const PRICE_CAP = 150000;

// ------------------------------------------------------------------- main
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
buildMoveTables();
buildPruneTables();
buildMitm();
if (DEBUG) console.error(`[v2] mitm size=${mitmSize}`);
const ids = readdirSync(I).sort();
const states = ids.map((id) => {
  const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  const cube = parseFacelets(facelets);
  if (cube === null) throw new Error(`${id}/cube.txt names no cube`);
  return makeState(cube);
});
let poolLeft = TOTAL_POOL;
// Pass 1: every cube, stop at 17.
for (const state of states) {
  if (poolLeft <= 0) break;
  poolLeft -= solvePass(state, Math.min(PASS1_ALLOWANCE, poolLeft), 12, 17);
}
// Pass 2: hardest cubes first, phase-1 depth 13, stop at 16.
for (let round = 0; round < 3 && poolLeft > 8000000; round++) {
  const hard = states
    .map((state, i) => ({ state, i }))
    .filter(({ state }) => state.bestLen > 17)
    .sort((a, b) => b.state.bestLen - a.state.bestLen || a.i - b.i);
  if (!hard.length) break;
  let improved = false;
  for (const { state } of hard) {
    if (poolLeft <= 8000000) break;
    const before = state.bestLen;
    poolLeft -= solvePass(state, Math.min(PASS2_ALLOWANCE, poolLeft), round === 0 ? 13 : 14, 16);
    if (state.bestLen < before) improved = true;
  }
  if (!improved && round >= 1) break;
}
// Pass 3: polish 17s toward 16, then 16s toward 15, while pool remains.
for (const target of [16, 15]) {
  for (let i = 0; i < states.length && poolLeft > 4000000; i++) {
    const state = states[i];
    if (state.bestLen !== target + 1) continue;
    poolLeft -= solvePass(state, Math.min(12000000, poolLeft), 13, target);
  }
}
if (DEBUG) console.error(`[v2] poolLeft=${poolLeft} lens=${states.map((s) => s.bestLen).join(',')}`);
for (let i = 0; i < ids.length; i++) {
  const moves = states[i].bestMoves || [];
  mkdirSync(join(O, ids[i]), { recursive: true });
  writeFileSync(join(O, ids[i], 'solution.txt'), moves.map(moveName).join(' ') + '\n');
}
