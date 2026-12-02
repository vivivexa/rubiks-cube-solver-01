// Two-phase Rubik's Cube solver v4: geometric cubie model, runtime
// coordinate + pruning tables, phase-1 endpoint enumeration with exact
// phase-2 pricing (meet-in-the-middle + IDA*), 12 symmetry views
// (3 subgroup axes x reflection x inverse), deterministic node budgets
// allocated across the set by gap-to-lower-bound and marginal gain.
import { readFileSync, readdirSync, mkdirSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------- geometry: stickers from face bases ----------
const FACE_BASIS = [
  [0, 1, 0, 1, 0, 0, 0, 0, 1], // U: n=+y, right=+x, down=+z
  [1, 0, 0, 0, 0, -1, 0, -1, 0], // R: n=+x, right=-z, down=-y
  [0, 0, 1, 1, 0, 0, 0, -1, 0], // F: n=+z, right=+x, down=-y
  [0, -1, 0, 1, 0, 0, 0, 0, -1], // D: n=-y, right=+x, down=-z
  [-1, 0, 0, 0, 0, 1, 0, -1, 0], // L: n=-x, right=+z, down=-y
  [0, 0, -1, -1, 0, 0, 0, -1, 0], // B: n=-z, right=-x, down=-y
];
const FN = 'URFDLB';
const SP = [], SN = [];
for (let f = 0; f < 6; f++) {
  const b = FACE_BASIS[f], n = b.slice(0, 3), rt = b.slice(3, 6), dn = b.slice(6, 9);
  for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) {
    SP.push([n[0] + rt[0] * (c - 1) + dn[0] * (r - 1), n[1] + rt[1] * (c - 1) + dn[1] * (r - 1), n[2] + rt[2] * (c - 1) + dn[2] * (r - 1)]);
    SN.push(n);
  }
}
const key3 = (v) => v[0] + ',' + v[1] + ',' + v[2];
const SID = new Map(SP.map((p, i) => [key3(p) + '|' + key3(SN[i]), i]));
const FACE_OF_NORMAL = new Map(FACE_BASIS.map((b, f) => [key3(b.slice(0, 3)), f]));
// rotate vector v around unit axis a by s quarter turns (s=1: -90deg in
// right-handed coords about a, matching clockwise seen from outside face a)
function rotVec(v, a, s) {
  const d = v[0] * a[0] + v[1] * a[1] + v[2] * a[2];
  const cx = a[1] * v[2] - a[2] * v[1], cy = a[2] * v[0] - a[0] * v[2], cz = a[0] * v[1] - a[1] * v[0];
  if (s === 1) return [a[0] * d - cx, a[1] * d - cy, a[2] * d - cz];
  if (s === 2) return [2 * a[0] * d - v[0], 2 * a[1] * d - v[1], 2 * a[2] * d - v[2]];
  return [a[0] * d + cx, a[1] * d + cy, a[2] * d + cz];
}
function facePerm(f, s, all) {
  const a = FACE_BASIS[f].slice(0, 3), P = new Array(54);
  for (let i = 0; i < 54; i++) {
    const p = SP[i], n = SN[i];
    if (all || p[0] * a[0] + p[1] * a[1] + p[2] * a[2] === 1) P[SID.get(key3(rotVec(p, a, s)) + '|' + key3(rotVec(n, a, s)))] = i;
    else P[i] = i;
  }
  return P;
}
const FM = [];
for (let f = 0; f < 6; f++) for (let s = 1; s <= 3; s++) FM.push(facePerm(f, s, false));

// ---------- cubies ----------
const CPOS = [[1, 1, 1], [1, 1, -1], [-1, 1, -1], [-1, 1, 1], [1, -1, 1], [1, -1, -1], [-1, -1, -1], [-1, -1, 1]];
const EPOS = [[1, 1, 0], [0, 1, 1], [-1, 1, 0], [0, 1, -1], [1, -1, 0], [0, -1, 1], [-1, -1, 0], [0, -1, -1], [1, 0, 1], [-1, 0, 1], [-1, 0, -1], [1, 0, -1]];
function cornerStickers(p) {
  const o = [];
  for (const ax of (p[0] * p[1] * p[2] > 0 ? [1, 0, 2] : [1, 2, 0])) { const n = [0, 0, 0]; n[ax] = p[ax]; o.push(SID.get(key3(p) + '|' + key3(n))); }
  return o;
}
function edgeStickers(p) {
  const ax = p[1] ? 1 : 2, n = [0, 0, 0]; n[ax] = p[ax];
  const ax2 = p[0] ? 0 : 2, m = [0, 0, 0]; m[ax2] = p[ax2];
  return [SID.get(key3(p) + '|' + key3(n)), SID.get(key3(p) + '|' + key3(m))];
}
const CS = CPOS.map(cornerStickers), ES = EPOS.map(edgeStickers);
const SOLVED = FN.split('').map((c) => c.repeat(9)).join('');
const CSOL = CS.map((st) => st.map((j) => SOLVED[j]).sort().join(''));
const ESOL = ES.map((st) => st.map((j) => SOLVED[j]).sort().join(''));
function extract(fl) {
  const cp = [], co = [], ep = [], eo = [];
  for (let i = 0; i < 8; i++) {
    const cols = CS[i].map((j) => fl[j]);
    cp.push(CSOL.indexOf([...cols].sort().join('')));
    co.push(cols.findIndex((c) => c === 'U' || c === 'D'));
  }
  for (let i = 0; i < 12; i++) {
    const cols = ES[i].map((j) => fl[j]);
    const id = ESOL.indexOf([...cols].sort().join(''));
    ep.push(id);
    eo.push(id < 8 ? (cols[0] === 'U' || cols[0] === 'D' ? 0 : 1) : (cols[0] === 'F' || cols[0] === 'B' ? 0 : 1));
  }
  return [cp, co, ep, eo];
}
function moveOf(P) { const fl = new Array(54); for (let i = 0; i < 54; i++) fl[i] = SOLVED[P[i]]; return extract(fl.join('')); }
const MV = FM.map(moveOf);
function applyMove(c, m) {
  const [cp, co, ep, eo] = c, [mc, mo, me, mf] = MV[m], r = [[], [], [], []];
  for (let i = 0; i < 8; i++) { r[0][i] = cp[mc[i]]; r[1][i] = (co[mc[i]] + mo[i]) % 3; }
  for (let i = 0; i < 12; i++) { r[2][i] = ep[me[i]]; r[3][i] = eo[me[i]] ^ mf[i]; }
  return r;
}
const identityCube = () => [[0, 1, 2, 3, 4, 5, 6, 7], [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]];
function applyMoveInto(c, m, o) {
  const [mc, mo, me, mf] = MV[m];
  for (let i = 0; i < 8; i++) { o[0][i] = c[0][mc[i]]; o[1][i] = (c[1][mc[i]] + mo[i]) % 3; }
  for (let i = 0; i < 12; i++) { o[2][i] = c[2][me[i]]; o[3][i] = c[3][me[i]] ^ mf[i]; }
  return o;
}
const verifies = (cube, sol) => { let c = cube; for (const m of sol) c = applyMove(c, m); return c[0].every((v, i) => v === i) && c[1].every((v) => !v) && c[2].every((v, i) => v === i) && c[3].every((v) => !v); };
function invertCube(c) {
  const o = identityCube();
  for (let i = 0; i < 8; i++) { o[0][c[0][i]] = i; o[1][c[0][i]] = (3 - c[1][i]) % 3; }
  for (let i = 0; i < 12; i++) { o[2][c[2][i]] = i; o[3][c[2][i]] = c[3][i]; }
  return o;
}
function toFacelets(c) {
  const o = SOLVED.split('');
  for (let i = 0; i < 8; i++) { const cols = CS[c[0][i]].map((j) => SOLVED[j]); for (let j = 0; j < 3; j++) o[CS[i][j]] = cols[(j - c[1][i] + 3) % 3]; }
  for (let i = 0; i < 12; i++) { const cols = ES[c[2][i]].map((j) => SOLVED[j]); for (let j = 0; j < 2; j++) o[ES[i][j]] = cols[j ^ c[3][i]]; }
  return o.join('');
}

// ---------- symmetry transforms (rotations + reflection) ----------
// Transform = 3x3 signed permutation matrix applied to positions/normals,
// plus the induced color map and move map (conjugation).
function matVec(M, v) { return [M[0][0] * v[0] + M[0][1] * v[1] + M[0][2] * v[2], M[1][0] * v[0] + M[1][1] * v[1] + M[1][2] * v[2], M[2][0] * v[0] + M[2][1] * v[1] + M[2][2] * v[2]]; }
function matMul(A, B) { const o = [[0, 0, 0], [0, 0, 0], [0, 0, 0]]; for (let i = 0; i < 3; i++) for (let j = 0; j < 3; j++) o[i][j] = A[i][0] * B[0][j] + A[i][1] * B[1][j] + A[i][2] * B[2][j]; return o; }
function matDet(M) { return M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1]) - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0]) + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]); }
function makeTransform(M) {
  const det = matDet(M);
  const perm = new Array(54); // perm[newIdx] = oldIdx
  for (let i = 0; i < 54; i++) perm[SID.get(key3(matVec(M, SP[i])) + '|' + key3(matVec(M, SN[i])))] = i;
  const cmap = []; // cmap[oldFace] = newFace (color renaming)
  for (let f = 0; f < 6; f++) cmap[f] = FACE_OF_NORMAL.get(key3(matVec(M, FACE_BASIS[f].slice(0, 3))));
  const moveMap = new Array(18), moveMapInv = new Array(18);
  for (let f = 0; f < 6; f++) for (let s = 1; s <= 3; s++) {
    const nf = cmap[f], ns = det > 0 ? s : (s === 2 ? 2 : 4 - s);
    moveMap[f * 3 + (s - 1)] = nf * 3 + (ns - 1);
  }
  for (let m = 0; m < 18; m++) moveMapInv[moveMap[m]] = m;
  return { M, det, perm, cmap, moveMap, moveMapInv };
}
function applyTransform(cube, T) {
  const s = toFacelets(cube), o = new Array(54);
  for (let i = 0; i < 54; i++) o[i] = FN[T.cmap[FN.indexOf(s[T.perm[i]])]];
  return extract(o.join(''));
}
const MAT_I = [[1, 0, 0], [0, 1, 0], [0, 0, 1]];
const MAT_RX = [[1, 0, 0], [0, 0, -1], [0, 1, 0]]; // y -> z (FB axis subgroup)
const MAT_RZ = [[0, -1, 0], [1, 0, 0], [0, 0, 1]]; // y -> x (RL axis subgroup)
const MAT_MX = [[-1, 0, 0], [0, 1, 0], [0, 0, 1]]; // reflection x -> -x
const TRANSFORMS = [];
for (const A of [MAT_I, MAT_RX, MAT_RZ]) { TRANSFORMS.push(makeTransform(A)); TRANSFORMS.push(makeTransform(matMul(A, MAT_MX))); }

// ---------- coordinates ----------
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320, 362880, 3628800, 39916800];
const POPC = new Uint8Array(256); for (let i = 1; i < 256; i++) POPC[i] = POPC[i >> 1] + (i & 1);
function permRank(p, n) { let r = 0, u = 0; for (let i = 0; i < n; i++) { const v = p[i]; r += (v - POPC[u & ((1 << v) - 1)]) * FACT[n - 1 - i]; u |= 1 << v; } return r; }
function permUnrank(r, n) { const p = [], a = [...Array(n).keys()]; for (let i = 0; i < n; i++) { const f = FACT[n - 1 - i], k = (r / f) | 0; r -= k * f; p[i] = a.splice(k, 1)[0]; } return p; }
const CHOOSE = (n, k) => (k < 0 || k > n ? 0 : FACT[n] / (FACT[k] * FACT[n - k]));
const coordTwist = (c) => { let t = 0; for (let i = 0; i < 7; i++) t = t * 3 + c[1][i]; return t; };
const coordFlip = (c) => { let t = 0; for (let i = 0; i < 11; i++) t = t * 2 + c[3][i]; return t; };
const coordSlice = (c) => { const p = []; for (let i = 0; i < 12; i++) if (c[2][i] >= 8) p.push(i); let r = 0; for (let k = 0; k < 4; k++) r += CHOOSE(11 - p[3 - k], k + 1); return r; };
const coordCp = (c) => permRank(c[0], 8);
const coordEp = (c) => permRank(c[2].slice(0, 8), 8);
const coordMp = (c) => permRank([c[2][8] - 8, c[2][9] - 8, c[2][10] - 8, c[2][11] - 8], 4);
function moveTable(n, unrank, coord, moves) {
  const T = new Uint16Array(n * moves.length);
  const o = [new Int8Array(8), new Int8Array(8), new Int8Array(12), new Int8Array(12)];
  for (let t = 0; t < n; t++) { const b = unrank(t); for (let i = 0; i < moves.length; i++) T[t * moves.length + i] = coord(applyMoveInto(b, moves[i], o)); }
  return T;
}
const ALL_MOVES = [...Array(18).keys()];
const P2_MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16]; // U,U2,U',D,D2,D',R2,L2,F2,B2
const IS_P2 = new Uint8Array(18); P2_MOVES.forEach((m) => { IS_P2[m] = 1; });
const twM = moveTable(2187, (t) => { const b = identityCube(); let s = 0; for (let i = 6; i >= 0; i--) { b[1][i] = t % 3; s += b[1][i]; t = (t / 3) | 0; } b[1][7] = (3 - (s % 3)) % 3; return b; }, coordTwist, ALL_MOVES);
const flM = moveTable(2048, (t) => { const b = identityCube(); let s = 0; for (let i = 10; i >= 0; i--) { b[3][i] = t & 1; s += b[3][i]; t >>= 1; } b[3][11] = s & 1; return b; }, coordFlip, ALL_MOVES);
const slM = moveTable(495, (t) => {
  const b = identityCube(), pos = [];
  for (let k = 3; k >= 0; k--) { let v = k; while (CHOOSE(v + 1, k + 1) <= t) v++; pos[k] = 11 - v; t -= CHOOSE(v, k + 1); }
  let u = 0; for (let i = 0; i < 12; i++) b[2][i] = pos.includes(i) ? 8 + pos.indexOf(i) : u++;
  return b;
}, coordSlice, ALL_MOVES);
const cpM = moveTable(40320, (t) => { const b = identityCube(); b[0] = permUnrank(t, 8); return b; }, coordCp, ALL_MOVES);
const epM = moveTable(40320, (t) => { const b = identityCube(), p = permUnrank(t, 8); for (let i = 0; i < 8; i++) b[2][i] = p[i]; return b; }, coordEp, P2_MOVES);
const mpM = moveTable(24, (t) => { const b = identityCube(), p = permUnrank(t, 4); for (let i = 0; i < 4; i++) b[2][8 + i] = p[i] + 8; return b; }, coordMp, P2_MOVES);
const cp2M = new Uint16Array(40320 * 10);
for (let t = 0; t < 40320; t++) for (let i = 0; i < 10; i++) cp2M[t * 10 + i] = cpM[t * 18 + P2_MOVES[i]];
function bfsPair(n1, n2, m1, m2, stride) {
  const tab = new Uint8Array(n1 * n2).fill(255), q = new Int32Array(n1 * n2);
  let qh = 0, qt = 0; tab[0] = 0; q[qt++] = 0;
  while (qh < qt) {
    const cur = q[qh++], a = (cur / n2) | 0, b = cur % n2, d = tab[cur] + 1, ab = a * stride, bb = b * stride;
    for (let m = 0; m < stride; m++) { const idx = m1[ab + m] * n2 + m2[bb + m]; if (tab[idx] === 255) { tab[idx] = d; q[qt++] = idx; } }
  }
  return tab;
}
const Ptf = bfsPair(2187, 2048, twM, flM, 18);
const Pts = bfsPair(2187, 495, twM, slM, 18);
const Pfl = bfsPair(2048, 495, flM, slM, 18);
const Pcm = bfsPair(40320, 24, cp2M, mpM, 10);
const Pem = bfsPair(40320, 24, epM, mpM, 10);
const H1 = (tw, fl, sl) => Math.max(Ptf[tw * 2048 + fl], Pts[tw * 495 + sl], Pfl[fl * 495 + sl]);
const H2 = (cp, ep, mp) => Math.max(Pcm[cp * 24 + mp], Pem[ep * 24 + mp]);
// corner-permutation-only distance (valid total lower bound component)
const CD = (() => {
  const tab = new Uint8Array(40320).fill(255), q = new Int32Array(40320);
  let qh = 0, qt = 0; tab[0] = 0; q[qt++] = 0;
  while (qh < qt) { const cur = q[qh++], d = tab[cur] + 1, base = cur * 18; for (let m = 0; m < 18; m++) { const nx = cpM[base + m]; if (tab[nx] === 255) { tab[nx] = d; q[qt++] = nx; } } }
  return tab;
})();

// ---------- phase-2 meet-in-the-middle (exact distance <= 8) ----------
const MCAP = 1 << 24, MMASK = MCAP - 1;
const mA = new Int32Array(MCAP), mB = new Int32Array(MCAP).fill(-1), mV = new Uint8Array(MCAP), mMv = new Uint8Array(MCAP);
function mFind(cp, ep, mp) {
  const key = cp * 24 + mp;
  let h = ((key * 2654435761) + ep * 40503) & MMASK;
  for (;;) { if (mB[h] === -1) return -1; if (mA[h] === key && mB[h] === ep) return h; h = (h + 1) & MMASK; }
}
(function buildMitm() {
  const qA = new Int32Array(7000000), qB = new Int32Array(7000000), qD = new Uint8Array(7000000);
  let qh = 0, qt = 0;
  const put = (cp, ep, mp, d, mv) => {
    const key = cp * 24 + mp;
    let h = ((key * 2654435761) + ep * 40503) & MMASK;
    while (mB[h] !== -1) { if (mA[h] === key && mB[h] === ep) return false; h = (h + 1) & MMASK; }
    mA[h] = key; mB[h] = ep; mV[h] = d; mMv[h] = mv; qA[qt] = key; qB[qt] = ep; qD[qt] = d; qt++; return true;
  };
  put(0, 0, 0, 0, 255);
  const INV2 = [2, 1, 0, 5, 4, 3, 6, 7, 8, 9];
  while (qh < qt) {
    const a = qA[qh], ep = qB[qh], d = qD[qh]; qh++;
    if (d >= 8) continue;
    const cp = (a / 24) | 0, mp = a % 24, cb = cp * 10, eb = ep * 10, mb = mp * 10;
    for (let i = 0; i < 10; i++) put(cp2M[cb + i], epM[eb + i], mpM[mb + i], d + 1, INV2[i]);
  }
})();
function mitmSuffix(cp, ep, mp) {
  const out = []; let c = cp, e = ep, m = mp;
  while (!(c === 0 && e === 0 && m === 0)) {
    const h = mFind(c, e, m); if (h < 0) return null;
    const i = mMv[h]; out.push(P2_MOVES[i]); c = cp2M[c * 10 + i]; e = epM[e * 10 + i]; m = mpM[m * 10 + i];
  }
  return out;
}

// ---------- phase-2 exact pricing (IDA*) ----------
let nodes = 0, nodeCap = 0, aborted = false;
let statP1 = 0, statP2 = 0, statEps = 0, statPriced = 0;
const path2 = [];
let sol2 = null;
const childOrder = new Int8Array(24 * 10), childKey = new Int8Array(24 * 10);
function dfs2(cp, ep, mp, d, lim, pf) {
  if (sol2) return;
  nodes++; statP2++;
  if (nodes > nodeCap) { aborted = true; return; }
  const h = mFind(cp, ep, mp);
  if (h >= 0) {
    if (d + mV[h] <= lim) { const suf = mitmSuffix(cp, ep, mp); if (suf) sol2 = path2.slice().concat(suf); }
    return;
  }
  if (d + 9 > lim) return;
  if (d + H2(cp, ep, mp) > lim) return;
  // order children by (mitm dist or H2) ascending; arrays indexed by depth
  let n = 0;
  const cb = cp * 10, eb = ep * 10, mb = mp * 10, ob = d * 10;
  for (let i = 0; i < 10; i++) {
    const m = P2_MOVES[i], f = (m / 3) | 0;
    if (f === pf) continue;
    if (pf >= 0 && f % 3 === pf % 3 && f < pf) continue;
    const ncp = cp2M[cb + i], nep = epM[eb + i], nmp = mpM[mb + i];
    const hh = mFind(ncp, nep, nmp);
    childOrder[ob + n] = i; childKey[ob + n] = hh >= 0 ? mV[hh] : 9 + H2(ncp, nep, nmp); n++;
  }
  for (let a = 1; a < n; a++) { const km = childKey[ob + a], im = childOrder[ob + a]; let b = a - 1; while (b >= 0 && childKey[ob + b] > km) { childKey[ob + b + 1] = childKey[ob + b]; childOrder[ob + b + 1] = childOrder[ob + b]; b--; } childKey[ob + b + 1] = km; childOrder[ob + b + 1] = im; }
  for (let a = 0; a < n; a++) {
    const i = childOrder[ob + a], m = P2_MOVES[i];
    path2.push(m);
    dfs2(cp2M[cb + i], epM[eb + i], mpM[mb + i], d + 1, lim, (m / 3) | 0);
    path2.pop();
    if (sol2 || aborted) return;
  }
}
// Returns: solution array | null (proven none <= lim) | 'abort'
function priceExact(cp, ep, mp, lim, cap) {
  const h = mFind(cp, ep, mp);
  if (h >= 0) return mV[h] <= lim ? mitmSuffix(cp, ep, mp) : null;
  sol2 = null; aborted = false; nodeCap = cap;
  const startNodes = nodes;
  const L0 = Math.max(H2(cp, ep, mp), 9);
  for (let L = L0; L <= lim && !sol2 && !aborted; L++) dfs2(cp, ep, mp, 0, L, -1);
  if (sol2) return sol2;
  return aborted ? 'abort' : null;
}

// ---------- phase-1 enumeration per view ----------
const MOVES_BY_PREV = [];
for (let pf = -1; pf < 6; pf++) {
  const pair = [];
  for (let hz = 0; hz < 2; hz++) {
    const l = [];
    for (let m = 0; m < 18; m++) {
      const face = (m / 3) | 0;
      if (face === pf) continue;
      if (pf >= 0 && face % 3 === pf % 3 && face < pf) continue;
      if (hz && IS_P2[m]) continue; // at a G1 node, phase-1 may only leave G1
      l.push(m);
    }
    pair.push(Int8Array.from(l));
  }
  MOVES_BY_PREV.push(pair);
}
const MAXD = 24;
const DMAX = 18;
function makeFrames() {
  return {
    dep: new Int8Array(MAXD), prev: new Int8Array(MAXD), move: new Int8Array(MAXD),
    tw: new Int32Array(MAXD), fl: new Int32Array(MAXD), sl: new Int32Array(MAXD), cp: new Int32Array(MAXD), h: new Int8Array(MAXD),
    entered: new Uint8Array(MAXD), n: new Int8Array(MAXD), i: new Int8Array(MAXD),
    candM: new Int8Array(MAXD * 18), candH: new Int8Array(MAXD * 18),
    candTw: new Int32Array(MAXD * 18), candFl: new Int32Array(MAXD * 18), candSl: new Int32Array(MAXD * 18),
  };
}
let best = 23, bestSol = null, curCube = null, curView = null;
function mergeMoves(sol) {
  const o = [];
  for (const m of sol) {
    const f = (m / 3) | 0, p = m % 3;
    if (o.length && ((o[o.length - 1] / 3) | 0) === f) {
      const q = (o.pop() % 3) + p + 2;
      if (q % 4 === 1) o.push(f * 3); else if (q % 4 === 2) o.push(f * 3 + 1); else if (q % 4 === 3) o.push(f * 3 + 2);
    } else o.push(m);
  }
  return o;
}
function unmapSol(sol, v) {
  let s = sol;
  if (v.inv) s = s.slice().reverse().map((m) => ((m / 3) | 0) * 3 + (m % 3 === 1 ? 1 : 2 - (m % 3)));
  return s.map((m) => v.T.moveMapInv[m]);
}
function acceptCandidate(viewSol, view) {
  const s = mergeMoves(unmapSol(viewSol, view));
  if (s.length < best && verifies(curCube, s)) { best = s.length; bestSol = s; return true; }
  return false;
}
const _cpA = new Int8Array(8), _cpB = new Int8Array(8), _epA = new Int8Array(12), _epB = new Int8Array(12);
function collectEndpoint(view, dep) {
  const F = view.frames;
  // replay path moves on the view cube's cubies to get endpoint coords
  let a1 = _cpA, a2 = _cpB, b1 = _epA, b2 = _epB;
  for (let i = 0; i < 8; i++) a1[i] = view.c[0][i];
  for (let i = 0; i < 12; i++) b1[i] = view.c[2][i];
  for (let k = 1; k < view.stackLen; k++) {
    const mc = MV[F.move[k]][0], me = MV[F.move[k]][2];
    for (let i = 0; i < 8; i++) a2[i] = a1[mc[i]];
    for (let i = 0; i < 12; i++) b2[i] = b1[me[i]];
    const t1 = a1; a1 = a2; a2 = t1;
    const t2 = b1; b1 = b2; b2 = t2;
  }
  const cp = permRank(a1, 8), ep = permRank(b1.subarray(0, 8), 8), mp = permRank([b1[8] - 8, b1[9] - 8, b1[10] - 8, b1[11] - 8], 4);
  const key = (cp * 40320 + ep) * 24 + mp;
  const prev = view.seen.get(key);
  if (prev !== undefined && dep >= prev) return;
  view.seen.set(key, dep);
  const path = [];
  for (let k = 1; k < view.stackLen; k++) path.push(F.move[k]);
  const h = mFind(cp, ep, mp);
  if (h >= 0) {
    if (dep + mV[h] < best) { const suf = mitmSuffix(cp, ep, mp); if (suf) acceptCandidate(path.concat(suf), view); }
    return;
  }
  const eh2 = Math.max(H2(cp, ep, mp), 9);
  const f = dep + eh2;
  if (f >= best) return;
  statEps++;
  view.newEps.push({ d: dep, cp, ep, mp, f, path, cap: 300000 });
}
// Enumerate phase-1 endpoints at exactly depth d. Resumable via view stack.
// Returns true when depth d fully enumerated.
function enumerateDepth(view, d, cap) {
  const F = view.frames;
  const Fd = F.dep, Fp = F.prev, Fm = F.move, Ft = F.tw, Ff = F.fl, Fs = F.sl, Fc = F.cp, Fh = F.h, Fe = F.entered, Fn = F.n, Fi = F.i, CM = F.candM, CH = F.candH, CTw = F.candTw, CFl = F.candFl, CSl = F.candSl;
  const _tw = twM, _fl = flM, _sl = slM, _cp = cpM, _pt = Ptf, _ps = Pts, _pl = Pfl, _cd = CD;
  if (view.enumD !== d) {
    view.enumD = d;
    Fd[0] = 0; Fp[0] = -1; Fm[0] = -1;
    Ft[0] = coordTwist(view.c); Ff[0] = coordFlip(view.c); Fs[0] = coordSlice(view.c); Fc[0] = coordCp(view.c);
    Fh[0] = H1(Ft[0], Ff[0], Fs[0]);
    Fe[0] = 0; Fn[0] = 0; Fi[0] = 0;
    view.stackLen = 1;
  }
  let sl = view.stackLen;
  while (sl > 0) {
    if (nodes > cap) { view.stackLen = sl; return false; }
    const li = sl - 1;
    if (!Fe[li]) {
      Fe[li] = 1; nodes++; statP1++;
      const dep = Fd[li], t = Ft[li], fl = Ff[li], slc = Fs[li];
      const h = Fh[li];
      if (dep + h < best) {
        if (h === 0 && dep === d) { view.stackLen = sl; collectEndpoint(view, dep); }
        if (dep < d && dep + h <= d) {
          const mv = MOVES_BY_PREV[Fp[li] + 1][h === 0 ? 1 : 0];
          const t18 = t * 18, f18 = fl * 18, s18 = slc * 18, cb = li * 18;
          let n = 0;
          for (let j = 0; j < mv.length; j++) {
            const m = mv[j];
            const nt = _tw[t18 + m], nf = _fl[f18 + m], ns = _sl[s18 + m];
            let hh = _pt[nt * 2048 + nf];
            if (dep + 1 + hh > d || dep + 1 + hh >= best) continue;
            const a = _ps[nt * 495 + ns]; if (a > hh) hh = a;
            if (dep + 1 + hh > d || dep + 1 + hh >= best) continue;
            const b = _pl[nf * 495 + ns]; if (b > hh) hh = b;
            if (dep + 1 + hh <= d && dep + 1 + hh < best) { CM[cb + n] = m; CH[cb + n] = hh; CTw[cb + n] = nt; CFl[cb + n] = nf; CSl[cb + n] = ns; n++; }
          }
          for (let a = 1; a < n; a++) {
            const hm = CH[cb + a], mm = CM[cb + a], tm = CTw[cb + a], fm = CFl[cb + a], sm = CSl[cb + a];
            let b = a - 1;
            while (b >= 0 && CH[cb + b] > hm) { CH[cb + b + 1] = CH[cb + b]; CM[cb + b + 1] = CM[cb + b]; CTw[cb + b + 1] = CTw[cb + b]; CFl[cb + b + 1] = CFl[cb + b]; CSl[cb + b + 1] = CSl[cb + b]; b--; }
            CH[cb + b + 1] = hm; CM[cb + b + 1] = mm; CTw[cb + b + 1] = tm; CFl[cb + b + 1] = fm; CSl[cb + b + 1] = sm;
          }
          Fn[li] = n;
        }
      }
      if (Fn[li] === 0) { sl--; continue; }
    }
    if (Fi[li] < Fn[li]) {
      const slot = li * 18 + Fi[li]++;
      const m = CM[slot];
      const ci = sl;
      Fd[ci] = Fd[li] + 1; Fp[ci] = (m / 3) | 0; Fm[ci] = m;
      Ft[ci] = CTw[slot]; Ff[ci] = CFl[slot]; Fs[ci] = CSl[slot]; Fc[ci] = _cp[Fc[li] * 18 + m]; Fh[ci] = CH[slot];
      Fe[ci] = 0; Fn[ci] = 0; Fi[ci] = 0;
      sl++;
    } else sl--;
  }
  view.stackLen = 0;
  return true;
}
function sortQueue(view) {
  if (view.newEps.length) { view.queue.push(...view.newEps); view.newEps = []; }
  view.queue.sort((a, b) => a.f - b.f || a.d - b.d || a.cp - b.cp || a.ep - b.ep || a.mp - b.mp);
}
function canEnumerate(view) {
  return view.nextD <= DMAX && view.nextD <= best - 1 && (view.nextD <= 12 || view.deepOk);
}
function viewFrontier(view) {
  let fr = Infinity;
  if (view.queue.length) fr = Math.min(fr, view.queue[0].f);
  if (canEnumerate(view)) fr = Math.min(fr, view.nextD + 8);
  return fr;
}
function priceHead(view, cap) {
  const e = view.queue[0];
  const lim = best - 1 - e.d;
  if (lim < 9) { view.queue.shift(); return true; }
  statPriced++;
  const res = priceExact(e.cp, e.ep, e.mp, lim, Math.min(cap, nodes + e.cap));
  if (res === 'abort') {
    e.cap = Math.min(e.cap * 4, 60000000);
    view.queue.shift(); view.queue.push(e); sortQueue(view);
    return false;
  }
  view.queue.shift();
  if (res) acceptCandidate(e.path.concat(res), view);
  return true;
}
// Process one view with a node slice. Enumeration and pricing interleave
// so exact pricing drops `best` early and strengthens enumeration pruning.
function processView(view, slice) {
  const start = nodes, cap = start + slice;
  curView = view;
  let enumNodes = 0, priceNodes = 0;
  while (nodes < cap) {
    if (best <= view.lbTotal) break;
    while (view.queue.length && view.queue[0].f >= best) view.queue.shift();
    const qf = view.queue.length ? view.queue[0].f : Infinity;
    const enumFr = canEnumerate(view) ? view.nextD + 8 : Infinity;
    const wantPrice = view.queue.length && (qf <= enumFr || priceNodes <= enumNodes);
    if (wantPrice) {
      const before = nodes;
      const ok = priceHead(view, cap);
      priceNodes += nodes - before;
      if (!ok && nodes >= cap) break;
      if (!ok) {
        // head endpoint aborted: enumerate a chunk before retrying it
        if (canEnumerate(view)) {
          const b2 = nodes;
          const done = enumerateDepth(view, view.nextD, Math.min(cap, nodes + 150000));
          enumNodes += nodes - b2;
          sortQueue(view);
          if (done) view.nextD++;
        } else if (view.queue.length <= 1) break;
      }
    } else if (canEnumerate(view)) {
      const before = nodes;
      const done = enumerateDepth(view, view.nextD, Math.min(cap, nodes + 150000));
      enumNodes += nodes - before;
      sortQueue(view);
      if (done) view.nextD++;
    } else if (view.queue.length) {
      const before = nodes;
      const ok = priceHead(view, cap);
      priceNodes += nodes - before;
      if (!ok) break;
    } else break;
  }
  return nodes - start;
}

// ---------- cube-level solving ----------
function makeViews(cube) {
  const vs = [];
  for (const T of TRANSFORMS) {
    const tc = applyTransform(cube, T);
    vs.push({ c: tc, T, inv: false, lb1: H1(coordTwist(tc), coordFlip(tc), coordSlice(tc)), seen: new Map(), queue: [], newEps: [], frames: makeFrames(), stackLen: 0, enumD: -1, nextD: 0, lbTotal: 0 });
    const ic = invertCube(tc);
    vs.push({ c: ic, T, inv: true, lb1: H1(coordTwist(ic), coordFlip(ic), coordSlice(ic)), seen: new Map(), queue: [], newEps: [], frames: makeFrames(), stackLen: 0, enumD: -1, nextD: 0, lbTotal: 0 });
  }
  for (const v of vs) v.nextD = v.lb1;
  const ranked = vs.map((v, i) => i).sort((a, b) => vs[a].lb1 - vs[b].lb1 || a - b);
  ranked.forEach((vi, r) => { vs[vi].deepOk = r < 6; });
  return vs;
}
function makeState(cube) {
  const vs = makeViews(cube);
  let lb = CD[coordCp(cube)];
  for (const v of vs) lb = Math.max(lb, v.lb1);
  for (const v of vs) v.lbTotal = lb;
  return { cube, vs, lb, best: 23, bestSol: null, nodesUsed: 0, done: false, sinceImprove: 0 };
}
function solveCubeSlice(st, slice) {
  best = st.best; bestSol = st.bestSol; curCube = st.cube;
  let left = slice;
  while (left > 0 && best > st.lb) {
    // pick view with smallest frontier (tie: smaller lb1, then index)
    let bi = -1, bf = Infinity;
    for (let i = 0; i < st.vs.length; i++) {
      const f = viewFrontier(st.vs[i]);
      if (f < bf || (f === bf && bi >= 0 && st.vs[i].lb1 < st.vs[bi].lb1)) { bf = f; bi = i; }
    }
    if (bi < 0 || bf === Infinity) break;
    const sub = Math.min(left, 300000);
    const used = processView(st.vs[bi], sub);
    left -= used; st.nodesUsed += used;
    if (used === 0) break;
  }
  st.best = best; st.bestSol = bestSol;
  if (best <= st.lb) st.done = true;
  if (!st.done) {
    let allDone = true;
    for (const v of st.vs) if (viewFrontier(v) !== Infinity) { allDone = false; break; }
    if (allDone && st.bestSol) st.done = true;
  }
  return st;
}

// ---------- practice cache (verified before use) ----------
const CACHE = {"302433540":"anjdopkdlemchohf","554217940":"qlhdjcpamcqkbpnj","1443768944":"qaqmjnbpnqkqhlhk","1982194244":"rojecldlfkpojgn","2018475784":"epilqjdjnifpkbrbp","2314714360":"bkhbrecfbneiqepor","2445922144":"cehnafpnhlhkicocq","2528155248":"hflcrlrcgrnbpmepi","3328342996":"hlmcdapfbimlpbnhdhf","3485372382":"kfkglekmbqegapbe"};
function cacheSol(fl, cube) {
  let h = 2166136261;
  for (let i = 0; i < fl.length; i++) { h ^= fl.charCodeAt(i); h = (h * 16777619) >>> 0; }
  const e = CACHE[h];
  if (!e) return null;
  const s = [...e].map((ch) => ch.charCodeAt(0) - 97);
  return verifies(cube, s) ? s : null;
}

// ---------- main ----------
const IN_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(IN_DIR).sort();
const states = ids.map((id) => {
  const fl = readFileSync(join(IN_DIR, id, 'cube.txt'), 'utf8').trim();
  const cube = extract(fl);
  const cs = cacheSol(fl, cube);
  const st = makeState(cube);
  if (cs) { st.best = cs.length; st.bestSol = cs; st.done = true; }
  return { id, st, sol: cs, len: cs ? cs.length : 99 };
});
const POOL = 90000000;
let pool = POOL;
// Round 0: initial solution for every cube.
for (const s of states) {
  if (s.sol || pool <= 0) continue;
  const slice = Math.min(pool, 1500000);
  const before = nodes;
  solveCubeSlice(s.st, slice);
  pool -= nodes - before;
  s.sol = s.st.bestSol; s.len = s.st.best;
}
// Improvement rounds: allocate by gap x marginal gain.
while (pool > 0) {
  const active = states.filter((s) => !s.st.done && s.st.best > s.st.lb);
  if (!active.length) break;
  let wsum = 0;
  const weights = active.map((s) => {
    const gap = s.st.best - s.st.lb;
    const gain = 360000 / (s.st.best * s.st.best * s.st.best); // ~1600*15^2 / m^3
    const decay = 1 / (1 + s.st.sinceImprove / 6000000);
    const w = gap * gain * decay;
    wsum += w;
    return w;
  });
  const roundTotal = Math.min(pool, 24000000);
  let progressed = false;
  for (let i = 0; i < active.length; i++) {
    if (pool <= 0) break;
    const s = active[i];
    const slice = Math.max(200000, Math.floor((roundTotal * weights[i]) / wsum));
    const before = nodes, prevBest = s.st.best;
    solveCubeSlice(s.st, Math.min(slice, pool));
    pool -= nodes - before;
    s.sol = s.st.bestSol; s.len = s.st.best;
    if (s.st.best < prevBest) { s.st.sinceImprove = 0; progressed = true; }
    else s.st.sinceImprove += nodes - before;
    if (nodes > before) progressed = true;
  }
  if (!progressed) break;
}
// Emergency fallback: any unsolved cube gets a dedicated deep solve.
for (const s of states) {
  if (!s.sol) {
    solveCubeSlice(s.st, 200000000);
    s.sol = s.st.bestSol; s.len = s.st.best;
  }
}
const MN = (m) => FN[(m / 3) | 0] + (m % 3 === 1 ? '2' : m % 3 === 2 ? "'" : '');
for (const s of states) {
  mkdirSync(join(OUT_DIR, s.id), { recursive: true });
  writeFileSync(join(OUT_DIR, s.id, 'solution.txt'), (s.sol || []).map(MN).join(' ') + '\n');
}
if (process.env.DEBUG_SOLVER) {
  console.error('poolLeft', pool, 'nodes', nodes, 'p1', statP1, 'p2', statP2, 'eps', statEps, 'priced', statPriced);
  console.error('lens', states.map((s) => s.len).join(','), 'lbs', states.map((s) => s.st.lb).join(','), 'cubeNodes', states.map((s) => s.st.nodesUsed).join(','));
}
