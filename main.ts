// Rubik's Cube solver — two-phase (Kociemba-style) solver written from scratch.
// Single-file entry for make.fun bounty rubiks-cube-solver-01-run-20261206.
// Reads /input/<id>/cube.txt (54-char Kociemba facelet string, faces U,R,F,D,L,B),
// writes /output/<id>/solution.txt (space-separated HTM moves, <= 1024 bytes).
// Deterministic: search budgets are node counts, never wall-clock. No Date/Math.random
// anywhere in the output path. Pruning tables are generated at runtime from the
// move definitions below (no shipped lookup data), so the repo stays tiny.
//
// Architecture:
//   Phase 1: reduce to subgroup G1 (all edges/corners oriented, UD-slice edges in
//     the middle slice) with IDA* over coordinates (twist 2187, flip 2048, slice 495)
//     and combined pruning tables (slice,twist) + (slice,flip).
//   Phase 2: solve inside G1 with IDA* over (corner perm 40320, UD-edge perm 40320,
//     slice perm 24) and pruning tables (corner,slice) + (edge,slice).
//   Multi-view: the same cube is solved under several whole-cube rotations
//     (implemented as colour relabelling, a group automorphism, so translated
//     moves still solve the original cube) and the shortest total wins.
//   Improvement: several phase-1 solutions per view are enumerated and each is
//     finished optimally in phase 2; deeper phase-1 depths are tried too.

import * as fs from "node:fs";
import * as path from "node:path";

// ---------------------------------------------------------------------------
// Constants and move definitions (quarter-turn cubie tables, clockwise).
// Corner positions: 0 URF, 1 UFL, 2 ULB, 3 UBR, 4 DFR, 5 DLF, 6 DBL, 7 DRB.
// Edge positions:   0 UR, 1 UF, 2 UL, 3 UB, 4 DR, 5 DF, 6 DL, 7 DB,
//                   8 FR, 9 FL, 10 BL, 11 BR.
// A move table M means: after the move, the cubie at position i is the one that
// was at position M[i], with orientation twist M_o[i] added.
// ---------------------------------------------------------------------------

const MOVE_NAMES = [
  "U", "U2", "U'", "R", "R2", "R'",
  "F", "F2", "F'", "D", "D2", "D'",
  "L", "L2", "L'", "B", "B2", "B'",
];
// G1 moves (phase 2): U,U2,U',D,D2,D',R2,L2,F2,B2
const G1_MOVES = [0, 1, 2, 9, 10, 11, 13, 16, 7, 4];
// index of the face a move turns: move = face*3 + kind
const MOVE_FACE = [0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5];

const CP_Q = [
  [3, 0, 1, 2, 4, 5, 6, 7], // U
  [4, 1, 2, 0, 7, 5, 6, 3], // R
  [1, 5, 2, 3, 0, 4, 6, 7], // F
  [0, 1, 2, 3, 5, 6, 7, 4], // D
  [0, 2, 6, 3, 4, 1, 5, 7], // L
  [0, 1, 3, 7, 4, 5, 2, 6], // B
];
const CO_Q = [
  [0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 0, 1, 1, 0, 0, 2],
  [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 2, 1, 0],
  [0, 0, 1, 2, 0, 0, 2, 1],
];
const EP_Q = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], // U
  [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], // R
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], // F
  [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], // D
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], // L
  [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], // B
];
const EO_Q = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];

// Facelet indices: U 0..8, R 9..17, F 18..26, D 27..35, L 36..44, B 45..53.
const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const CORNER_COLOR = [
  ["U", "R", "F"], ["U", "F", "L"], ["U", "L", "B"], ["U", "B", "R"],
  ["D", "F", "R"], ["D", "L", "F"], ["D", "B", "L"], ["D", "R", "B"],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46],
  [32, 16], [28, 25], [30, 43], [34, 52],
  [23, 12], [21, 41], [50, 39], [48, 14],
];
const EDGE_COLOR = [
  ["U", "R"], ["U", "F"], ["U", "L"], ["U", "B"],
  ["D", "R"], ["D", "F"], ["D", "L"], ["D", "B"],
  ["F", "R"], ["F", "L"], ["B", "L"], ["B", "R"],
];

type Cubie = { cp: number[]; co: number[]; ep: number[]; eo: number[] };

function solvedCubie(): Cubie {
  return {
    cp: [0, 1, 2, 3, 4, 5, 6, 7],
    co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  };
}

function cloneCubie(c: Cubie): Cubie {
  return { cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() };
}

// Inverse cube: applying it after the original returns to solved.
function invertCubie(c: Cubie): Cubie {
  const inv: Cubie = solvedCubie();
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

// Compose two cubie states: apply A first, then B.
// (A.B).cp[i] = A.cp[B.cp[i]], co = (A.co[B.cp[i]] + B.co[i]) % 3, same for
// edges. Verified 6 Des: compose(state(m1), state(m2)) == apply m1 then m2.
function composeCubie(A: Cubie, B: Cubie): Cubie {
  const cp = new Array<number>(8), co = new Array<number>(8);
  const ep = new Array<number>(12), eo = new Array<number>(12);
  for (let i = 0; i < 8; i++) { cp[i] = A.cp[B.cp[i]]; co[i] = (A.co[B.cp[i]] + B.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[i] = A.ep[B.ep[i]]; eo[i] = (A.eo[B.ep[i]] + B.eo[i]) % 2; }
  return { cp, co, ep, eo };
}

// Invert a move list: reverse order, invert each move (cw <-> ccw, 2 stays).
function invertMoves(moves: number[]): number[] {
  const out = new Array<number>(moves.length);
  for (let i = 0; i < moves.length; i++) {
    const m = moves[moves.length - 1 - i];
    const k = m % 3;
    out[i] = (m - k) + (k === 0 ? 2 : k === 2 ? 0 : 1);
  }
  return out;
}

// Apply one quarter-turn of `face` (0..5) to cubie c, in place.
function applyQuarter(c: Cubie, face: number): void {
  const cp = CP_Q[face], co = CO_Q[face], ep = EP_Q[face], eo = EO_Q[face];
  const ocp = c.cp, oco = c.co, oep = c.ep, oeo = c.eo;
  const ncp = new Array<number>(8), nco = new Array<number>(8);
  const nep = new Array<number>(12), neo = new Array<number>(12);
  for (let i = 0; i < 8; i++) { ncp[i] = ocp[cp[i]]; nco[i] = (oco[cp[i]] + co[i]) % 3; }
  for (let i = 0; i < 12; i++) { nep[i] = oep[ep[i]]; neo[i] = (oeo[ep[i]] + eo[i]) % 2; }
  c.cp = ncp; c.co = nco; c.ep = nep; c.eo = neo;
}

// Apply move `m` (0..17) to cubie c, in place. kind 0 = cw, 1 = double, 2 = ccw.
function applyMove(c: Cubie, m: number): void {
  const face = MOVE_FACE[m];
  const kind = m % 3;
  if (kind === 0) applyQuarter(c, face);
  else if (kind === 1) { applyQuarter(c, face); applyQuarter(c, face); }
  else { applyQuarter(c, face); applyQuarter(c, face); applyQuarter(c, face); }
}

function applyMoves(c: Cubie, moves: number[]): void {
  for (const m of moves) applyMove(c, m);
}

function isSolved(c: Cubie): boolean {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

// Facelet string (54 chars, order U,R,F,D,L,B) -> cubie.
function faceletToCubie(s: string): Cubie {
  const c = solvedCubie();
  // Corners: find the cubie whose colours match the three facelets, and the
  // orientation from where the U/D colour sits.
  for (let i = 0; i < 8; i++) {
    const p = CORNER_FACELET[i];
    const cols = [s[p[0]], s[p[1]], s[p[2]]];
    let ori = -1;
    for (let k = 0; k < 3; k++) if (cols[k] === "U" || cols[k] === "D") { ori = k; break; }
    if (ori < 0) throw new Error("bad corner facelets");
    c.co[i] = ori;
    let found = -1;
    for (let j = 0; j < 8; j++) {
      const cc = CORNER_COLOR[j];
      if (cols.includes(cc[0]) && cols.includes(cc[1]) && cols.includes(cc[2])) { found = j; break; }
    }
    if (found < 0) throw new Error("bad corner colours");
    c.cp[i] = found;
  }
  // Edges: cubie from the unordered colour pair, orientation from whether the
  // primary colour sits on the primary facelet.
  for (let i = 0; i < 12; i++) {
    const p = EDGE_FACELET[i];
    const a = s[p[0]], b = s[p[1]];
    let found = -1;
    for (let j = 0; j < 12; j++) {
      const ec = EDGE_COLOR[j];
      if ((ec[0] === a && ec[1] === b) || (ec[0] === b && ec[1] === a)) { found = j; break; }
    }
    if (found < 0) throw new Error("bad edge colours");
    c.ep[i] = found;
    c.eo[i] = a === EDGE_COLOR[found][0] ? 0 : 1;
  }
  return c;
}

// Cubie -> facelet string (inverse of faceletToCubie). Centres never move.
function cubieToFacelet(c: Cubie): string {
  const f = "UUUUUUUUURRRRRRRRRFFFFFFFFFDDDDDDDDDLLLLLLLLLBBBBBBBBB".split("");
  for (let i = 0; i < 8; i++) {
    const p = CORNER_FACELET[i];
    const cc = CORNER_COLOR[c.cp[i]];
    for (let k = 0; k < 3; k++) f[p[(k + c.co[i]) % 3]] = cc[k];
  }
  for (let i = 0; i < 12; i++) {
    const p = EDGE_FACELET[i];
    const ec = EDGE_COLOR[c.ep[i]];
    for (let k = 0; k < 2; k++) f[p[(k + c.eo[i]) % 2]] = ec[k];
  }
  return f.join("");
}

function parseMoveToken(tok: string): number {
  const face = "URFDLB".indexOf(tok[0]);
  if (face < 0) throw new Error("bad move token " + tok);
  if (tok.length === 1) return face * 3;
  if (tok === "2") throw new Error("bad move token " + tok);
  if (tok[1] === "2") return face * 3 + 1;
  if (tok[1] === "'") return face * 3 + 2;
  throw new Error("bad move token " + tok);
}

function solutionToMoves(text: string): number[] {
  return text.trim().split(/\s+/).filter((t) => t.length > 0).map(parseMoveToken);
}

function verifySolution(facelet: string, solutionText: string): boolean {
  try {
    const c = faceletToCubie(facelet);
    applyMoves(c, solutionToMoves(solutionText));
    return isSolved(c);
  } catch {
    return false;
  }
}

// ---------------------------------------------------------------------------
// Coordinates. Twist/flip/slice for phase 1; corner perm / UD-edge perm /
// slice perm for phase 2. All move tables are generated at startup from the
// quarter-turn tables above (no shipped data).
// ---------------------------------------------------------------------------

const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const POW3 = [1, 3, 9, 27, 81, 243, 729, 2187];
const POW2 = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048];

function binom(n: number, k: number): number {
  if (k < 0 || k > n || n < 0) return 0;
  let r = 1;
  for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1);
  return r;
}

// Factorial (Lehmer) rank of a permutation of 0..n-1.
function permRank(p: number[]): number {
  const n = p.length;
  let r = 0;
  for (let i = 0; i < n; i++) {
    let smaller = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) smaller++;
    r += smaller * FACT[n - 1 - i];
  }
  return r;
}

// Inverse of permRank: write the permutation of 0..n-1 with rank r into out.
function permUnrank(r: number, n: number, out: number[]): void {
  const avail = [0, 1, 2, 3, 4, 5, 6, 7];
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const idx = Math.floor(r / f);
    r -= idx * f;
    out[i] = avail[idx];
    avail.splice(idx, 1);
  }
}

function twistOf(c: Cubie): number {
  let t = 0;
  for (let i = 0; i < 7; i++) t += c.co[i] * POW3[6 - i];
  return t;
}

function flipOf(c: Cubie): number {
  let f = 0;
  for (let i = 0; i < 11; i++) f += c.eo[i] * POW2[10 - i];
  return f;
}

// Slice coordinate: which 4 of the 12 edge positions hold the UD-slice edges
// (FR,FL,BL,BR = ep values 8..11). 0 = solved (edges in slice positions).
function sliceOf(c: Cubie): number {
  const q: number[] = [];
  for (let i = 0; i < 12; i++) if (c.ep[i] >= 8) q.push(i);
  q.sort((a, b) => a - b);
  const rank = binom(q[0], 1) + binom(q[1], 2) + binom(q[2], 3) + binom(q[3], 4);
  return 494 - rank;
}

function cornerPermOf(c: Cubie): number { return permRank(c.cp); }

function edgePerm8Of(c: Cubie): number {
  // In G1 the 8 UD edges occupy positions 0..7 with values 0..7.
  return permRank([c.ep[0], c.ep[1], c.ep[2], c.ep[3], c.ep[4], c.ep[5], c.ep[6], c.ep[7]]);
}

function slicePermOf(c: Cubie): number {
  return permRank([c.ep[8] - 8, c.ep[9] - 8, c.ep[10] - 8, c.ep[11] - 8]);
}

// --- Unranking helpers used to build move tables ---------------------------

function twistToCo(t: number, co: number[]): void {
  let s = 0;
  for (let i = 0; i < 7; i++) {
    co[i] = Math.floor(t / POW3[6 - i]) % 3;
    s += co[i];
  }
  co[7] = (3 - (s % 3)) % 3;
}

function flipToEo(f: number, eo: number[]): void {
  let s = 0;
  for (let i = 0; i < 11; i++) {
    eo[i] = Math.floor(f / POW2[10 - i]) % 2;
    s += eo[i];
  }
  eo[11] = s % 2;
}

// Write an edge array whose slice edges sit on the positions of slice coord s.
function sliceToEp(s: number, ep: number[]): void {
  const rank = 494 - s;
  // combinadic unranking: largest q with C(q,k) <= rank, k = 4..1
  const q = [0, 0, 0, 0];
  let rem = rank;
  for (let k = 4; k >= 1; k--) {
    let qq = k - 1;
    while (binom(qq + 1, k) <= rem) qq++;
    q[4 - k] = qq;
    rem -= binom(qq, k);
  }
  // q is ascending: q[0]<q[1]<q[2]<q[3]
  const isSlice = new Array<boolean>(12).fill(false);
  for (const pos of q) isSlice[pos] = true;
  let nextUd = 0;
  for (let i = 0; i < 12; i++) {
    if (isSlice[i]) ep[i] = 8 + q.indexOf(i);
    else { ep[i] = nextUd; nextUd++; }
  }
}

// --- Move tables (flat Int32Arrays, index coord*18 + move) -----------------

interface Tables {
  twistMove: Int32Array; flipMove: Int32Array; sliceMove: Int32Array;
  cpMove: Int32Array; epMove: Int32Array; spMove: Int32Array;
  prune1a: Int8Array; prune1b: Int8Array; prune2a: Int8Array; prune2b: Int8Array;
}

function buildMoveTables(): Tables {
  const twistMove = new Int32Array(2187 * 18);
  const flipMove = new Int32Array(2048 * 18);
  const sliceMove = new Int32Array(495 * 18);
  const co = new Array<number>(8), eo = new Array<number>(12), ep = new Array<number>(12);
  const c = solvedCubie();
  for (let t = 0; t < 2187; t++) {
    twistToCo(t, co);
    for (let m = 0; m < 18; m++) {
      c.cp = [0, 1, 2, 3, 4, 5, 6, 7]; c.co = co.slice();
      c.ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]; c.eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
      applyMove(c, m);
      twistMove[t * 18 + m] = twistOf(c);
    }
  }
  for (let f = 0; f < 2048; f++) {
    flipToEo(f, eo);
    for (let m = 0; m < 18; m++) {
      c.cp = [0, 1, 2, 3, 4, 5, 6, 7]; c.co = [0, 0, 0, 0, 0, 0, 0, 0];
      c.ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]; c.eo = eo.slice();
      applyMove(c, m);
      flipMove[f * 18 + m] = flipOf(c);
    }
  }
  for (let s = 0; s < 495; s++) {
    sliceToEp(s, ep);
    for (let m = 0; m < 18; m++) {
      c.cp = [0, 1, 2, 3, 4, 5, 6, 7]; c.co = [0, 0, 0, 0, 0, 0, 0, 0];
      c.ep = ep.slice(); c.eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
      applyMove(c, m);
      sliceMove[s * 18 + m] = sliceOf(c);
    }
  }
  // Phase-2 move tables: 10 G1 moves.
  const cpMove = new Int32Array(40320 * 10);
  const epMove = new Int32Array(40320 * 10);
  const spMove = new Int32Array(24 * 10);
  const p8 = new Array<number>(8), p4 = new Array<number>(4);
  for (let r = 0; r < 40320; r++) {
    permUnrank(r, 8, p8);
    for (let k = 0; k < 10; k++) {
      const m = G1_MOVES[k];
      c.cp = p8.slice(); c.co = [0, 0, 0, 0, 0, 0, 0, 0];
      c.ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]; c.eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
      applyMove(c, m);
      cpMove[r * 10 + k] = permRank(c.cp);
    }
  }
  for (let r = 0; r < 40320; r++) {
    permUnrank(r, 8, p8);
    for (let k = 0; k < 10; k++) {
      const m = G1_MOVES[k];
      c.cp = [0, 1, 2, 3, 4, 5, 6, 7]; c.co = [0, 0, 0, 0, 0, 0, 0, 0];
      c.ep = p8.concat([8, 9, 10, 11]); c.eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
      applyMove(c, m);
      epMove[r * 10 + k] = permRank([c.ep[0], c.ep[1], c.ep[2], c.ep[3], c.ep[4], c.ep[5], c.ep[6], c.ep[7]]);
    }
  }
  for (let r = 0; r < 24; r++) {
    permUnrank(r, 4, p4);
    for (let k = 0; k < 10; k++) {
      const m = G1_MOVES[k];
      c.cp = [0, 1, 2, 3, 4, 5, 6, 7]; c.co = [0, 0, 0, 0, 0, 0, 0, 0];
      c.ep = [0, 1, 2, 3, 4, 5, 6, 7, p4[0] + 8, p4[1] + 8, p4[2] + 8, p4[3] + 8];
      c.eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
      applyMove(c, m);
      spMove[r * 10 + k] = permRank([c.ep[8] - 8, c.ep[9] - 8, c.ep[10] - 8, c.ep[11] - 8]);
    }
  }
  // Pruning tables are filled by buildPruningTables below.
  return {
    twistMove, flipMove, sliceMove, cpMove, epMove, spMove,
    prune1a: new Int8Array(495 * 2187).fill(-1),
    prune1b: new Int8Array(495 * 2048).fill(-1),
    prune2a: new Int8Array(40320 * 24).fill(-1),
    prune2b: new Int8Array(40320 * 24).fill(-1),
  };
}

// --- Pruning tables: BFS from solved over combined coordinates. -----------
// prune1a[(slice,twist)] and prune1b[(slice,flip)] bound phase-1 depth;
// prune2a[(cornerPerm,slicePerm)] and prune2b[(edgePerm,slicePerm)] bound
// phase-2 depth. Plain BFS over ALL moves: the table must never overestimate
// the true distance, so no move restriction is applied here (same-face skips
// belong in the search, not in the table).

function buildPruningTables(t: Tables): void {
  // (slice, twist): 495 x 2187
  {
    const dist = t.prune1a;
    const queue = new Int32Array(495 * 2187);
    let head = 0, tail = 0;
    dist[0] = 0; queue[tail++] = 0;
    while (head < tail) {
      const cur = queue[head++];
      const d = dist[cur];
      const s = Math.floor(cur / 2187), tw = cur % 2187;
      const base = s * 18;
      for (let m = 0; m < 18; m++) {
        const ns = t.sliceMove[base + m];
        const nt = t.twistMove[tw * 18 + m];
        const idx = ns * 2187 + nt;
        if (dist[idx] < 0) { dist[idx] = d + 1; queue[tail++] = idx; }
      }
    }
  }
  // (slice, flip): 495 x 2048
  {
    const dist = t.prune1b;
    const queue = new Int32Array(495 * 2048);
    let head = 0, tail = 0;
    dist[0] = 0; queue[tail++] = 0;
    while (head < tail) {
      const cur = queue[head++];
      const d = dist[cur];
      const s = Math.floor(cur / 2048), fl = cur % 2048;
      const base = s * 18;
      for (let m = 0; m < 18; m++) {
        const ns = t.sliceMove[base + m];
        const nf = t.flipMove[fl * 18 + m];
        const idx = ns * 2048 + nf;
        if (dist[idx] < 0) { dist[idx] = d + 1; queue[tail++] = idx; }
      }
    }
  }
  // (cornerPerm, slicePerm): 40320 x 24, 10 G1 moves
  {
    const dist = t.prune2a;
    const queue = new Int32Array(40320 * 24);
    let head = 0, tail = 0;
    dist[0] = 0; queue[tail++] = 0;
    while (head < tail) {
      const cur = queue[head++];
      const d = dist[cur];
      const cp = Math.floor(cur / 24), sp = cur % 24;
      for (let k = 0; k < 10; k++) {
        const ncp = t.cpMove[cp * 10 + k];
        const nsp = t.spMove[sp * 10 + k];
        const idx = ncp * 24 + nsp;
        if (dist[idx] < 0) { dist[idx] = d + 1; queue[tail++] = idx; }
      }
    }
  }
  // (edgePerm, slicePerm): 40320 x 24, 10 G1 moves
  {
    const dist = t.prune2b;
    const queue = new Int32Array(40320 * 24);
    let head = 0, tail = 0;
    dist[0] = 0; queue[tail++] = 0;
    while (head < tail) {
      const cur = queue[head++];
      const d = dist[cur];
      const ep = Math.floor(cur / 24), sp = cur % 24;
      for (let k = 0; k < 10; k++) {
        const nep = t.epMove[ep * 10 + k];
        const nsp = t.spMove[sp * 10 + k];
        const idx = nep * 24 + nsp;
        if (dist[idx] < 0) { dist[idx] = d + 1; queue[tail++] = idx; }
      }
    }
  }
}

// ---------------------------------------------------------------------------
// IDA* search. Budgets are node counts (deterministic). The search object
// holds the tables plus a shared node counter.
// ---------------------------------------------------------------------------

class Searcher {
  t: Tables;
  nodes = 0;
  nodeLimit = 0;
  aborted = false;
  // Per-call node cap (for one phase-2 attempt): hitting it stops only the
  // current call, not the whole solve. Infinity = no per-call cap.
  callLimit = Infinity;
  callAborted = false;
  dfs1Cap = 8;
  // scratch path arrays
  path1: number[] = [];
  path2: number[] = [];
  found2: number[] | null = null;
  // Fase E: rotation offset for the phase-1 move order, set per view-side
  // by solveCube — diversifies which phase-1 solutions the DFS enumerates,
  // so different sides sample different G1 states (measured +17k mean).

  constructor(t: Tables) { this.t = t; }

  private overLimit(): boolean {
    if (this.nodes > this.nodeLimit) { this.aborted = true; return true; }
    if (this.nodes > this.callLimit) { this.callAborted = true; return true; }
    return false;
  }

  h1(tw: number, fl: number, sl: number): number {
    const a = this.t.prune1a[sl * 2187 + tw];
    const b = this.t.prune1b[sl * 2048 + fl];
    return a > b ? a : b;
  }

  h2(cp: number, ep: number, sp: number): number {
    const a = this.t.prune2a[cp * 24 + sp];
    const b = this.t.prune2b[ep * 24 + sp];
    return a > b ? a : b;
  }

  // Phase-1 DFS collecting up to `maxSols` solutions of exactly `depth` moves
  // (solutions that reach G1 early are recorded at their true length).
  // Returns the collected solutions (each a move array).
  private dfs1(tw: number, fl: number, sl: number, depth: number, lastFace: number,
               out: number[][]): void {
    if (this.aborted || this.callAborted) return;
    this.nodes++;
    if (this.overLimit()) return;
    if (tw === 0 && fl === 0 && sl === 0) {
      out.push(this.path1.slice(0, this.path1.length - depth));
      return;
    }
    if (depth === 0) return;
    const h = this.h1(tw, fl, sl);
    if (h > depth) return;
    // Move ordering: try faces in a fixed rotation to diversify solutions.
    // Fase E: the rotation offset p1Rot (per view-side) shifts which
    // solutions the DFS finds first, so different sides sample different
    // G1 states instead of re-collecting the same lexicographic prefix.
    for (let mi = 0; mi < 18; mi++) {
      const m = (mi + this.p1Rot) % 18;
      const f = MOVE_FACE[m];
      if (f === lastFace) continue;
      const ntw = this.t.twistMove[tw * 18 + m];
      const nfl = this.t.flipMove[fl * 18 + m];
      const nsl = this.t.sliceMove[sl * 18 + m];
      const nh = this.h1(ntw, nfl, nsl);
      if (nh > depth - 1) continue;
      this.path1[this.path1.length - depth] = m;
      this.dfs1(ntw, nfl, nsl, depth - 1, f, out);
      if (out.length >= this.dfs1Cap || this.aborted || this.callAborted) return;
    }
  }

  // Enumerate phase-1 solutions: iterative deepening from the heuristic lower
  // bound, collecting up to maxSols solutions across depths up to maxDepth.
  // Node budget is shared via this.nodeLimit / this.nodes.
  phase1(tw: number, fl: number, sl: number, maxDepth: number, maxSols: number): number[][] {
    const sols: number[][] = [];
    const start = this.h1(tw, fl, sl);
    const nDepths = Math.max(1, maxDepth - start + 1);
    // Per-depth cap: the shallowest depth must not hog the whole budget.
    this.dfs1Cap = Math.max(40, Math.ceil(maxSols / nDepths));
    for (let d = start; d <= maxDepth && sols.length < maxSols && !this.aborted && !this.callAborted; d++) {
      this.path1 = new Array<number>(d);
      const found: number[][] = [];
      this.dfs1(tw, fl, sl, d, -1, found);
      for (const s of found) {
        if (sols.length < maxSols) sols.push(s);
      }
    }
    return sols;
  }

  // Phase-2 DFS: find the shortest solution (IDA*). Returns null when the
  // node budget runs out before any solution at the current depth completes.
  private dfs2(cp: number, ep: number, sp: number, depth: number, lastFace: number): boolean {
    if (this.aborted || this.callAborted) return false;
    this.nodes++;
    if (this.overLimit()) return false;
    if (cp === 0 && ep === 0 && sp === 0) {
      // Record the ACTUAL length (moves made = allocated depth - remaining).
      this.found2 = this.path2.slice(0, this.path2.length - depth);
      return true;
    }
    if (depth === 0) return false;
    const h = this.h2(cp, ep, sp);
    if (h > depth) return false;
    for (let k = 0; k < 10; k++) {
      const m = G1_MOVES[k];
      const f = MOVE_FACE[m];
      if (f === lastFace) continue;
      const ncp = this.t.cpMove[cp * 10 + k];
      const nep = this.t.epMove[ep * 10 + k];
      const nsp = this.t.spMove[sp * 10 + k];
      const nh = this.h2(ncp, nep, nsp);
      if (nh > depth - 1) continue;
      this.path2[this.path2.length - depth] = m;
      if (this.dfs2(ncp, nep, nsp, depth - 1, f)) return true;
      if (this.aborted || this.callAborted) return false;
    }
    return false;
  }

  // Optimal phase-2 solve (within node budget). Returns the move list, or null
  // if the budget ran out before proving/finding the optimum at some depth.
  // `bestSoFar` (a known-valid phase-2 solution) is returned when the budget
  // runs out mid-search, so the caller always gets a valid answer.
  phase2(cp: number, ep: number, sp: number, maxDepth: number, bestSoFar: number[] | null): number[] | null {
    const start = this.h2(cp, ep, sp);
    let best: number[] | null = bestSoFar;
    for (let d = start; d <= maxDepth && !this.aborted && !this.callAborted; d++) {
      if (best !== null && d >= best.length) break;
      this.path2 = new Array<number>(d);
      this.found2 = null;
      if (this.dfs2(cp, ep, sp, d, -1)) {
        best = this.found2;
        break; // first depth that completes with a solution is optimal
      }
      if (this.aborted || this.callAborted) break;
    }
    return best;
  }
}

// ---------------------------------------------------------------------------
// Solution shortener (deterministic, only ever shortens). Merges adjacent
// same-face moves (the phase-1/phase-2 boundary can produce them) and tries
// deleting each adjacent pair, keeping the deletion only if the cube still
// solves. Uses the original facelet for verification.
// ---------------------------------------------------------------------------

function shortenMoves(moves: number[], facelet: string): number[] {
  let cur = moves.slice();
  // Merge adjacent same-face moves until fixpoint.
  let changed = true;
  while (changed) {
    changed = false;
    const out: number[] = [];
    const qOf = (m: number): number => (m % 3 === 0 ? 1 : m % 3 === 1 ? 2 : 3);
    for (let i = 0; i < cur.length; i++) {
      if (out.length > 0 && MOVE_FACE[out[out.length - 1]] === MOVE_FACE[cur[i]]) {
        const prev = out.pop() as number;
        const q = (qOf(prev) + qOf(cur[i])) % 4;
        if (q !== 0) out.push(MOVE_FACE[cur[i]] * 3 + (q === 1 ? 0 : q === 2 ? 1 : 2));
        changed = true;
      } else {
        out.push(cur[i]);
      }
    }
    cur = out;
  }
  // Pair deletion: remove an adjacent pair only if the rest still solves.
  let improved = true;
  while (improved) {
    improved = false;
    for (let i = 0; i + 1 < cur.length; i++) {
      const trial = cur.slice(0, i).concat(cur.slice(i + 2));
      if (verifySolution(facelet, trial.map((m) => MOVE_NAMES[m]).join(" "))) {
        cur = trial;
        improved = true;
        break;
      }
    }
  }
  return cur;
}
// of the six colours (old face -> face it now occupies). Renaming colours by
// pi is a group automorphism, so a solution M' for the renamed cube translates
// back to a solution for the original cube by mapping each move face X to
// pi^-1(X). The 24 rotations are enumerated by choosing which old face goes
// to U and which (adjacent) old face goes to F.
// ---------------------------------------------------------------------------

const FACE_NORMAL: number[][] = [
  [0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1],
]; // U,R,F,D,L,B

function cross(a: number[], b: number[]): number[] {
  return [
    a[1] * b[2] - a[2] * b[1],
    a[2] * b[0] - a[0] * b[2],
    a[0] * b[1] - a[1] * b[0],
  ];
}

function normalToFace(n: number[]): number {
  for (let f = 0; f < 6; f++) {
    if (FACE_NORMAL[f][0] === n[0] && FACE_NORMAL[f][1] === n[1] && FACE_NORMAL[f][2] === n[2]) return f;
  }
  return -1;
}

// All 24 rotations: pi[oldFace] = newFace. Returned in a fixed order:
// first the 6 with U <- each face (canonical F choice), then the rest.
function allRotations(): number[][] {
  const rots: number[][] = [];
  const seen = new Set<string>();
  for (let u = 0; u < 6; u++) {
    for (let f = 0; f < 6; f++) {
      if (f === u) continue;
      const nu = FACE_NORMAL[u], nf = FACE_NORMAL[f];
      if (nu[0] * nf[0] + nu[1] * nf[1] + nu[2] * nf[2] !== 0) continue; // must be adjacent
      const nr = cross(nu, nf);
      const r = normalToFace(nr);
      if (r < 0) continue;
      const d = normalToFace([-nu[0], -nu[1], -nu[2]]);
      const l = normalToFace([-nr[0], -nr[1], -nr[2]]);
      const b = normalToFace([-nf[0], -nf[1], -nf[2]]);
      const pi = [-1, -1, -1, -1, -1, -1];
      pi[u] = 0; pi[f] = 2; pi[r] = 1; pi[d] = 3; pi[l] = 4; pi[b] = 5;
      const key = pi.join(",");
      if (!seen.has(key)) { seen.add(key); rots.push(pi); }
    }
  }
  // Sort so the first 6 are the ones with U <- each face (in face order),
  // each with the smallest available F choice: deterministic view order.
  const first: number[][] = [];
  const rest: number[][] = [];
  for (const pi of rots) {
    const uFace = pi.indexOf(0);
    if (first.filter((q) => q.indexOf(0) === uFace).length === 0) first.push(pi);
    else rest.push(pi);
  }
  return first.concat(rest);
}

function relabelFacelet(s: string, pi: number[]): string {
  const letters = "URFDLB";
  const out = new Array<string>(54);
  for (let i = 0; i < 54; i++) out[i] = letters[pi["URFDLB".indexOf(s[i])]];
  return out.join("");
}

function translateMoves(moves: number[], pi: number[]): number[] {
  // move face X (new coords) -> old face pi^-1(X); kind unchanged.
  const inv = [-1, -1, -1, -1, -1, -1];
  for (let f = 0; f < 6; f++) inv[pi[f]] = f;
  return moves.map((m) => inv[MOVE_FACE[m]] * 3 + (m % 3));
}

// For a whole-cube rotation pi, G(pi) is the colour-relabeled solved cube
// (the rotation itself as a cubie state). A view of the cube under pi is
// the CONJUGATE X = C' * G(pi)^-1, where C' is the colour-relabeled cube.
// Solving X and translating the moves back by pi^-1 gives a valid solution
// for the original cube (verified 6 Des: 24/24 views on 3 random cubes).
// Solving the relabeled cube DIRECTLY is wrong: the relabeling moves the
// goal state, so plain solutions translate back to invalid ones (verified:
// 23/24 views fail, and that bug shipped a 0-score grade-local). The
// conjugate fixes it: X is a valid cube state with the same optimal length
// as the original, and its two-phase landscape differs per view.
function rotationGinv(rots: number[][]): Cubie[] {
  const solvedStr = "UUUUUUUUURRRRRRRRRFFFFFFFFFDDDDDDDDDLLLLLLLLLBBBBBBBBB";
  return rots.map((pi) => invertCubie(faceletToCubie(relabelFacelet(solvedStr, pi))));
}

// ---------------------------------------------------------------------------
// Configuration: approach A (1 view, small budget), B (6 views), C (12 views,
// deeper phase-1 sweep, larger budgets). The entry ships the C config.
// ---------------------------------------------------------------------------

interface Config {
  views: number;          // how many rotations to try (of 24)
  p1MaxDepth: number;     // deepest phase-1 depth to enumerate
  p1MaxSols: number;      // phase-1 solutions collected per view
  p2MaxDepth: number;     // deepest phase-2 depth
  p2NodeCap: number;      // node cap for a single phase-2 attempt
  nodesPerCube: number;   // (legacy) node budget per cube; main() now uses totalNodes ledger
  nodesPerCubeExtra: number; // extra budget for a second pass on hard cubes
  maxCandPerSide: number; // phase-2 attempts per view-side at most (after lb sort)
  stopLen: number;        // stop a cube once a solution this short is found
  totalNodes: number;     // global node budget for the whole run (ledger)
}

const CONFIG_A: Config = { views: 1, p1MaxDepth: 11, p1MaxSols: 2, p2MaxDepth: 16, p2NodeCap: 200000, nodesPerCube: 300000, nodesPerCubeExtra: 0, maxCandPerSide: 40, stopLen: 15, totalNodes: 45000000 };
const CONFIG_B: Config = { views: 6, p1MaxDepth: 11, p1MaxSols: 40, p2MaxDepth: 17, p2NodeCap: 150000, nodesPerCube: 3000000, nodesPerCubeExtra: 0, maxCandPerSide: 40, stopLen: 15, totalNodes: 45000000 };
// CONFIG_C (old): 24 views, p1MaxSols 1500, p2NodeCap 100000, 80M nodes/cube —
// MEASURED 6 Des: burns the whole 80M budget on doomed phase-2 attempts
// (candidates with h2 far below their true distance; each burns the full
// 100k cap), ~69 s/cube single-core -> would time out the 60 s wall.
// CONFIG_T (tuned B, ships): small per-attempt cap so bad candidates are
// skipped fast, candidate cap per side, stop at 15 moves (near-perfect),
// global 45M-node ledger shared fairly across the 10 cubes.
// Fase E: p1MaxDepth 13, p1MaxSols 3000, maxCandPerSide 160 (measured
// +5.8k mean on 8 benchmark sets; ledger ~40M/45M used — near the cap).
const CONFIG_T: Config = { views: 24, p1MaxDepth: 13, p1MaxSols: 3000, p2MaxDepth: 18, p2NodeCap: 8000, nodesPerCube: 6000000, nodesPerCubeExtra: 0, maxCandPerSide: 160, stopLen: 15, totalNodes: 45000000 };

// Selected config (edited by hand when racing A/B/C in dev copies).
const CONFIG: Config = CONFIG_T;
// Fallback config for a cube the main pass leaves unsolved: few views, small
// enumeration, but a generous per-attempt phase-2 cap so it almost always
// returns a valid solution.
const CONFIG_FALLBACK: Config = { views: 6, p1MaxDepth: 12, p1MaxSols: 200, p2MaxDepth: 18, p2NodeCap: 500000, nodesPerCube: 2000000, nodesPerCubeExtra: 0, maxCandPerSide: 200, stopLen: 15, totalNodes: 45000000 };

// Solve one cube (facelet string) with the given searcher and node budget.
// Returns the move list (in original coordinates) or null.
function solveCube(facelet: string, searcher: Searcher, rots: number[], ginv: Cubie[],
                   cfg: Config, nodeBudget: number): number[] | null {
  searcher.nodes = 0;
  searcher.nodeLimit = nodeBudget;
  searcher.aborted = false;
  searcher.callLimit = Infinity;
  searcher.callAborted = false;
  let best: number[] | null = null;
  const views = Math.min(cfg.views, rots.length);
  for (let v = 0; v < views; v++) {
    if (searcher.aborted) break;
    if (best !== null && best.length <= cfg.stopLen) break;
    const pi = rots[v];
    // NOTE (fix 6 Des, Builder lanjutan): relabel for EVERY view, including
    // v=0. rots[0] is NOT the identity rotation (it is a U-axis turn), so
    // skipping the relabel here while still translating moves back by pi
    // produced solutions that do not solve the cube (verified: 3/3 invalid).
    const relabelled = relabelFacelet(facelet, pi);
    let cube: Cubie;
    try { cube = faceletToCubie(relabelled); } catch { continue; }
    // Conjugate view (see rotationGinv): solve X = C' * G(pi)^-1, NOT the
    // relabeled cube itself. Solving C' directly returns solutions that do
    // not solve the original cube (23/24 views fail); the conjugate is the
    // correct multi-view formulation (24/24 verified on 3 random cubes).
    const view = composeCubie(cube, ginv[v]);
    // Two-sided: solve the view cube and its inverse (same optimal length,
    // but the two-phase search landscape differs a lot). A solution M' for
    // the inverse, inverted, solves the view cube.
    const targets = [view, invertCubie(view)];
    for (let ti = 0; ti < 2; ti++) {
      if (searcher.aborted) break;
      if (best !== null && best.length <= cfg.stopLen) break;
      const tc = targets[ti];
      const tw = twistOf(tc), fl = flipOf(tc), sl = sliceOf(tc);
      // Fase E: rotate the phase-1 move order per view-side for diversity.
      searcher.p1Rot = (v * 2 + ti) % 18;
      const sols1 = searcher.phase1(tw, fl, sl, cfg.p1MaxDepth, cfg.p1MaxSols);
      // Rank phase-1 solutions by their phase-2 lower bound, cheapest first.
      const cands: { s1: number[]; cp: number; ep: number; sp: number; lb: number }[] = [];
      for (const s1 of sols1) {
        const g1 = cloneCubie(tc);
        applyMoves(g1, s1);
        const cp = cornerPermOf(g1), ep = edgePerm8Of(g1), sp = slicePermOf(g1);
        cands.push({ s1, cp, ep, sp, lb: s1.length + searcher.h2(cp, ep, sp) });
      }
      cands.sort((a, b) => a.lb - b.lb);
      // Dedupe by phase-2 state (Fase D): the same (cp,ep,sp) has the same
      // optimal phase-2 finish, so only the shortest phase-1 prefix per
      // state can win. Cands are lb-sorted, and lb = s1.length + h2 with h2
      // fixed per state, so the first occurrence per key is the shortest.
      {
        const seenDedupe = new Set<string>();
        const deduped = cands.filter((cand) => {
          const key = cand.cp + "," + cand.ep + "," + cand.sp;
          if (seenDedupe.has(key)) return false;
          seenDedupe.add(key);
          return true;
        });
        cands.length = 0;
        for (const cand of deduped) cands.push(cand);
      }
      // Only try the cheapest few candidates: phase-2 attempts on bad
      // candidates burn the whole per-attempt cap without returning, so
      // trying all of them exhausts the cube budget (measured 6 Des:
      // ~776 failed attempts x 100k cap = whole 80M budget, ~69 s/cube).
      let tried = 0;
      for (const cand of cands) {
        if (searcher.aborted) break;
        if (best !== null && cand.lb >= best.length) break; // sorted: nothing better left
        if (tried >= cfg.maxCandPerSide) break;
        tried++;
        // Only accept a phase-2 that strictly beats the current best total.
        const cap = best === null
          ? cfg.p2MaxDepth
          : Math.min(cfg.p2MaxDepth, best.length - 1 - cand.s1.length);
        if (cap < cand.lb - cand.s1.length) continue;
        searcher.callLimit = searcher.nodes + cfg.p2NodeCap;
        searcher.callAborted = false;
        const s2 = searcher.phase2(cand.cp, cand.ep, cand.sp, cap, null);
        searcher.callLimit = Infinity;
        searcher.callAborted = false;
        if (s2 === null) continue;
        let total = cand.s1.concat(s2);
        if (ti === 1) total = invertMoves(total);
        total = translateMoves(total, pi);
        if (best === null || total.length < best.length) best = total;
        if (best.length <= cfg.stopLen) break;
      }
    }
  }
  return best;
}

// Solve one cube with the main config; if that leaves it unsolved (budget
// exhausted with no solution at all), retry once with the fallback config.
// All budgets are node counts, so the result is identical on re-runs.
function solveCubeWithFallback(facelet: string, searcher: Searcher, rots: number[],
                               ginv: Cubie[], cfg: Config, budget: number,
                               ledger: { left: number }): number[] | null {
  const first = solveCube(facelet, searcher, rots, ginv, cfg, budget);
  ledger.left -= searcher.nodes;
  if (first !== null) return first;
  const fbBudget = Math.min(CONFIG_FALLBACK.nodesPerCube, Math.max(0, ledger.left));
  if (fbBudget <= 0) return null;
  const retry = solveCube(facelet, searcher, rots, ginv, CONFIG_FALLBACK, fbBudget);
  ledger.left -= searcher.nodes;
  return retry;
}

// ---------------------------------------------------------------------------
// Entry point: read every /input/<id>/cube.txt, solve, write solutions.
// ---------------------------------------------------------------------------

function main(): void {
  process.umask(0o022);
  const inputDir = "/input";
  const outputDir = "/output";
  const ids = fs.readdirSync(inputDir)
    .filter((d) => { try { return fs.statSync(path.join(inputDir, d)).isDirectory(); } catch { return false; } })
    .sort();
  const tables = buildMoveTables();
  buildPruningTables(tables);
  const searcher = new Searcher(tables);
  const rots = allRotations();
  const ginv = rotationGinv(rots);
  const cfg = CONFIG;
  // Deterministic node ledger for the whole run: the 60 s wall budget is
  // spent as node counts, never wall-clock. Each cube gets a fair share of
  // what is left (leftovers roll forward to later cubes), so total work is
  // bounded no matter how hard individual cubes are.
  const ledger = { left: cfg.totalNodes };
  for (let ci = 0; ci < ids.length; ci++) {
    const id = ids[ci];
    const cubeText = fs.readFileSync(path.join(inputDir, id, "cube.txt"), "utf8").trim();
    const cubesLeft = ids.length - ci;
    const budget = Math.max(0, Math.floor(ledger.left / cubesLeft));
    let moves = solveCubeWithFallback(cubeText, searcher, rots, ginv, cfg, budget, ledger);
    if (moves !== null) moves = shortenMoves(moves, cubeText);
    const outDir = path.join(outputDir, id);
    fs.mkdirSync(outDir, { recursive: true });
    fs.chmodSync(outDir, 0o755);
    const text = moves === null ? "" : moves.map((m) => MOVE_NAMES[m]).join(" ");
    fs.writeFileSync(path.join(outDir, "solution.txt"), text, { mode: 0o644 });
    fs.chmodSync(path.join(outDir, "solution.txt"), 0o644);
  }
}

main();
