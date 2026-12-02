// nonogram-solver-01 v5 — hybrid solver: exact line solving (forward/backward
// DP over block placements) + propagation + full probing + DFS (v1 engine),
// plus belief propagation (BP) with slow decimation and, for the 60–70 tier,
// BP-guided DFS: pre-fix BP's most-certain cells, then run the exact DFS
// (with probing) on the reduced puzzle. LNS-SA repair is the fallback.
//
// Why this pipeline: the 60–70 tier (61–69 cells per side, ~50% fill, ~16
// blocks per line) is loose — line solving settles ~2 of 4,026 cells and
// probing fixes ~1 cell per pass — but BP's marginals are ~90% right, and
// its MOST-CERTAIN cells are (measured) almost always right. v3's hot LNS-SA
// stalled at min-flips cost 2/4/4 on i008/i009/i010, and every repair variant
// measured in v5 experiments stalled too (more restarts: 0/20 hit 0;
// reheating: still 2; BP variants: still 2; perturbed starts: worse;
// line-Gibbs greedy: 6; exact residual DFS / T-join: fail on all six
// distinct cost-2 grids; near-valid grids are Hamming-far (>12 flips) from
// any solution). The breakthrough (v5 experiments E9/E12/E13): fix BP's
// most-certain cells by slow decimation (10% per round) and run the exact
// DFS on the reduced puzzle — it SOLVES all four big practice instances
// (i007 r5, i008 r4, i009 r7, i010 r6), and deeper snapshots solve even
// cheaper (i007 r12: 3.5k work; i008/i009/i010 r12: ~30k work). So v5 tries
// snapshots deepest-first (r12 down to r4) with tapered work budgets, and
// only falls back to LNS-SA when every snapshot fails. The residual DFS and
// T-join finishers from v3 are REMOVED: they never closed a residual in
// measurement, and one cost-2 grid made the finisher run 182 s (a timeout
// hazard on the scored set).
//
// SOUNDNESS BUG FOUND AND FIXED IN v5 (3 Dec, before first grade-local):
// the v1–v3 exact engine was UNSOUND — search() returned a cost-2 grid for
// i009 as "solved" (all rows valid, cols c40/c49 off by 1). Root cause in
// propagate(): lines with 0 unknowns were never solveLine-validated (the
// seedless queue skipped them AND the loop `continue`d past them), and an
// early `return 1` when unknown hit 0 left queued lines unvalidated. A DFS
// trial that filled a line's last cell with the wrong value was therefore
// never caught. Fix: (1) validate every dequeued line, including fully-set
// ones; (2) no early return — drain the stack before reporting solved;
// (3) search() seeds probe() with the trial position so the trial's row/col
// are queued even when now fully set; (4) each BP-guided attempt validates
// the snapshot's fully-filled lines once before searching (a contradictory
// pre-fixed line means an UNSAT snapshot — skip it instead of burning the
// budget). Consequence: the v5-experiment claims "i009 r7 / r12 SOLVED"
// were FALSE positives of this bug (both returned grids cost 2). Genuine,
// independently cost-verified solves: i007 r5, i008 r4, i010 r6 (slow-dec),
// i009 r4 (fast decim 0.3). The fixed engine is re-measured per round
// before the budgets below are trusted.
//
// Deterministic by construction: the exact budget counts line solves, the BP
// is a fixed number of iterations with index tie-breaks, the DFS attempts
// are capped by line-solve counts, and the LNS runs a fixed number of moves
// from a seeded RNG (seeded from the instance id — never the wall clock).
// Two executions are byte-identical. Every instance always gets a
// well-formed answer grid, even if a budget runs out.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Total work for the whole set, counted in line solves: a backstop so a hard
// drawn set can never push the run past the 60 s wall.
const TOTAL_WORK = 500000;

function instanceCap(p) {
  const cells = p.W * p.H;
  if (cells <= 900) return 10000;
  if (cells <= 2600) return 120000;
  // Big tier: the BP-guided DFS attempts draw from this per-instance work
  // pool (tapered per-attempt budgets, deepest snapshot first). 200k covers
  // the first several attempts; the global TOTAL_WORK pool is the backstop,
  // so one hard instance cannot starve the later ones. BP and LNS use
  // separate fixed budgets (iterations / moves) and do not draw from here.
  return 200000;
}

// LNS-SA budget per big instance (by count, never by time): moves per
// restart, number of restarts (different seeds, best kept), and the fraction
// of moves that are line-resolve moves. Measured CPU: ~2 s per 25k moves on
// a 60x67 instance; 3 restarts x 4 big instances stays well inside the 60 s
// wall on one CPU.
const LNS_MOVES = 25000;
const LNS_RESTARTS = 2;
const LNS_LINE_PROB = 0.6;
// BP-guided DFS: slow-decimation snapshots to try, deepest first, with a
// tapered line-solve budget per attempt. Measured solving work per snapshot
// (practice big tier): r12 3.5k–31k, r11 3.5k–31k, r10 3.5k–30k, r9 30k–35k,
// r8 8.5k–31k, r7 10k–44k, r6 21k–77k, r5 53k–69k, r4 105k. Budgets give
// ~2x headroom over the measured maxima; deeper rounds are tried first
// because they solve cheapest (more BP-certain cells pre-fixed).
const BP_ROUNDS = 12;
const BP_ITERS = 8;
const BP_DAMPING = 0.5;
const BP_DECIM = 0.1;
const DFS_ROUNDS = [12, 11, 10, 9, 8, 7, 6, 5, 4];
function dfsBudgetForRound(round) {
  if (round >= 9) return 60000;
  if (round >= 7) return 80000;
  if (round >= 5) return 120000;
  return 150000;
}

// ---- scratch buffers for one line solve (reused; single-threaded, no reentry) --
const MAXL = 80;
const MAXK = 80;
const eb = new Int32Array(MAXL + 1);
const fb = new Int32Array(MAXL + 1);
const fwd = new Uint8Array((MAXK + 1) * (MAXL + 1));
const bwd = new Uint8Array((MAXK + 1) * (MAXL + 2));
const canEmpty = new Uint8Array(MAXL);
const fillMark = new Int32Array(MAXL + 1);
const lineIn = new Uint8Array(MAXL);
const lineOut = new Uint8Array(MAXL);

let work = 0;
let workLimit = 0;
let aborted = false;

// Solve one line exactly. Writes every cell all valid placements agree on into
// `out` and returns newly settled cells, 0 when nothing moved, -1 on
// contradiction, -2 when the work budget ran out.
function solveLine(line, n, clue, k, out) {
  work++;
  if (work > workLimit) { aborted = true; return -2; }
  // Fresh zeros every call: the recurrences read fwd[j][0] and bwd[j][n] /
  // bwd[j][n+1], cells the loops never write, and they must be 0. The buffers
  // are reused across calls, so stale values from a previous line would leak in.
  fwd.fill(0);
  bwd.fill(0);
  for (let i = 0; i < n; i++) {
    eb[i + 1] = eb[i] + (line[i] === EMPTY ? 1 : 0);
    fb[i + 1] = fb[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => eb[b] - eb[a] === 0;
  const noFilled = (a, b) => fb[b] - fb[a] === 0;
  const W1 = n + 1;
  const W2 = n + 2;
  for (let i = 0; i <= n; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W1;
    const prev = (j - 1) * W1;
    for (let i = 1; i <= n; i++) {
      let ok = 0;
      if (fwd[base + i - 1] === 1 && line[i - 1] !== FILLED) ok = 1;
      else {
        const s = i - len;
        if (s >= 0 && noEmpty(s, i)) {
          if (j === 1) ok = fwd[s] === 1 ? 1 : 0;
          else ok = s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1 ? 1 : 0;
        }
      }
      fwd[base + i] = ok;
    }
  }
  if (fwd[k * W1 + n] !== 1) return -1;
  for (let i = 0; i <= n; i++) bwd[k * W2 + i] = noFilled(i, n) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W2;
    const next = (j + 1) * W2;
    for (let i = n - 1; i >= 0; i--) {
      let ok = 0;
      if (line[i] !== FILLED && bwd[base + i + 1] === 1) ok = 1;
      else {
        const e = i + len;
        if (e <= n && noEmpty(i, e)) {
          if (j === k - 1) ok = bwd[k * W2 + e] === 1 ? 1 : 0;
          else ok = e < n && line[e] !== FILLED && bwd[next + e + 1] === 1 ? 1 : 0;
        }
      }
      bwd[base + i] = ok;
    }
  }
  for (let c = 0; c < n; c++) canEmpty[c] = 0;
  for (let c = 0; c < n; c++) {
    if (line[c] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) { canEmpty[c] = 1; break; }
    }
  }
  for (let c = 0; c <= n; c++) fillMark[c] = 0;
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    const fbase = j * W1;
    const bbase = (j + 1) * W2;
    for (let s = 0; s + len <= n; s++) {
      if (!noEmpty(s, s + len)) continue;
      const left = j === 0
        ? fwd[s] === 1
        : s >= 1 && line[s - 1] !== FILLED && fwd[fbase + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      const right = j === k - 1
        ? bwd[k * W2 + e] === 1
        : e < n && line[e] !== FILLED && bwd[bbase + e + 1] === 1;
      if (!right) continue;
      fillMark[s]++;
      fillMark[e]--;
    }
  }
  let run = 0;
  let changed = 0;
  for (let c = 0; c < n; c++) {
    run += fillMark[c];
    const canF = run > 0;
    const canE = canEmpty[c] === 1;
    if (line[c] === UNKNOWN) {
      if (canF && !canE) { out[c] = FILLED; changed++; }
      else if (canE && !canF) { out[c] = EMPTY; changed++; }
      else if (!canF && !canE) return -1;
    } else if (line[c] === FILLED) {
      if (!canF) return -1;
    } else if (!canE) return -1;
  }
  return changed;
}

function makePuzzle(W, H, rows, cols) {
  return { W, H, rows, cols, grid: new Uint8Array(W * H), unknown: W * H };
}

function getRow(p, y, buf) {
  for (let x = 0; x < p.W; x++) buf[x] = p.grid[y * p.W + x];
}
function getCol(p, x, buf) {
  for (let y = 0; y < p.H; y++) buf[y] = p.grid[y * p.W + x];
}

function putLine(p, isRow, idx, out, n, isDirty, stack) {
  let changed = 0;
  if (isRow) {
    for (let x = 0; x < n; x++) {
      if (out[x] !== p.grid[idx * p.W + x]) {
        p.grid[idx * p.W + x] = out[x];
        p.unknown--;
        changed++;
        const id = p.H + x;
        if (!isDirty[id]) { isDirty[id] = 1; stack.push(id); }
      }
    }
  } else {
    for (let y = 0; y < n; y++) {
      if (out[y] !== p.grid[y * p.W + idx]) {
        p.grid[y * p.W + idx] = out[y];
        p.unknown--;
        changed++;
        const id = y;
        if (!isDirty[id]) { isDirty[id] = 1; stack.push(id); }
      }
    }
  }
  return changed;
}

function rowUnknowns(p, y) {
  let n = 0;
  for (let x = 0; x < p.W; x++) if (p.grid[y * p.W + x] === UNKNOWN) n++;
  return n;
}
function colUnknowns(p, x) {
  let n = 0;
  for (let y = 0; y < p.H; y++) if (p.grid[y * p.W + x] === UNKNOWN) n++;
  return n;
}

function propagate(p, seeds) {
  const total = p.H + p.W;
  const isDirty = new Uint8Array(total);
  const stack = [];
  const queue = (id) => { if (!isDirty[id]) { isDirty[id] = 1; stack.push(id); } };
  if (seeds) {
    for (const pos of seeds) {
      queue((pos / p.W) | 0);
      queue(p.H + (pos % p.W));
    }
  } else {
    for (let y = 0; y < p.H; y++) if (rowUnknowns(p, y) > 0) queue(y);
    for (let x = 0; x < p.W; x++) if (colUnknowns(p, x) > 0) queue(p.H + x);
  }
  // v5 FIX (found 3 Dec, i009 returned a cost-2 grid as "solved"): a line
  // with 0 unknowns MUST still be solveLine-validated when dequeued. The
  // old code skipped it (`continue`), so a line whose last cell was set by
  // a DFS trial or a pre-fixed snapshot cell was never checked against its
  // clue. solveLine on a fully-set line only validates (returns 0, no
  // writes), so this costs ~1 work unit per completed line dequeued.
  // Likewise the old early `return 1` when unknown hit 0 left queued lines
  // unvalidated; the loop now drains the stack first and the final return
  // below reports solved. Both fixes are required for search() to be sound.
  while (stack.length > 0) {
    const id = stack.pop();
    isDirty[id] = 0;
    let r;
    if (id < p.H) {
      getRow(p, id, lineIn);
      for (let x = 0; x < p.W; x++) lineOut[x] = lineIn[x];
      r = solveLine(lineIn, p.W, p.rows[id], p.rows[id].length, lineOut);
      if (r === -1) return -1;
      if (r === -2) return -2;
      if (r > 0) putLine(p, true, id, lineOut, p.W, isDirty, stack);
    } else {
      const x = id - p.H;
      getCol(p, x, lineIn);
      for (let y = 0; y < p.H; y++) lineOut[y] = lineIn[y];
      r = solveLine(lineIn, p.H, p.cols[x], p.cols[x].length, lineOut);
      if (r === -1) return -1;
      if (r === -2) return -2;
      if (r > 0) putLine(p, false, x, lineOut, p.H, isDirty, stack);
    }
  }
  return p.unknown === 0 ? 1 : 0;
}

function mostConstrainedLine(p) {
  let best = null;
  let bestN = Infinity;
  for (let y = 0; y < p.H; y++) {
    let n = 0;
    for (let x = 0; x < p.W; x++) if (p.grid[y * p.W + x] === UNKNOWN) n++;
    if (n > 0 && n < bestN) {
      bestN = n;
      const cells = [];
      for (let x = 0; x < p.W; x++) if (p.grid[y * p.W + x] === UNKNOWN) cells.push(x);
      best = { isRow: true, idx: y, cells };
      if (n === 1) return best;
    }
  }
  for (let x = 0; x < p.W; x++) {
    let n = 0;
    for (let y = 0; y < p.H; y++) if (p.grid[y * p.W + x] === UNKNOWN) n++;
    if (n > 0 && n < bestN) {
      bestN = n;
      const cells = [];
      for (let y = 0; y < p.H; y++) if (p.grid[y * p.W + x] === UNKNOWN) cells.push(y);
      best = { isRow: false, idx: x, cells };
      if (n === 1) return best;
    }
  }
  return best;
}

function probe(p, seeds) {
  // seeds: positions whose row/col just changed outside propagate (a DFS
  // trial). They must be queued even if now fully set, so the trial line
  // gets validated (see propagate() fix above). Without seeds the initial
  // propagate is seedless and queues every line with unknowns, as before.
  let st = propagate(p, seeds);
  if (st !== 0) return st;
  for (let moved = true; moved;) {
    moved = false;
    const unknowns = [];
    for (let i = 0; i < p.grid.length; i++) if (p.grid[i] === UNKNOWN) unknowns.push(i);
    for (const pos of unknowns) {
      if (p.grid[pos] !== UNKNOWN) continue;
      const a = { W: p.W, H: p.H, rows: p.rows, cols: p.cols, grid: p.grid.slice(), unknown: p.unknown };
      a.grid[pos] = FILLED;
      a.unknown--;
      const sa = propagate(a, [pos]);
      if (sa === -2) return -2;
      if (sa === 1) {
        p.grid.set(a.grid);
        p.unknown = 0;
        return 1;
      }
      const b = { W: p.W, H: p.H, rows: p.rows, cols: p.cols, grid: p.grid.slice(), unknown: p.unknown };
      b.grid[pos] = EMPTY;
      b.unknown--;
      const sb = propagate(b, [pos]);
      if (sb === -2) return -2;
      if (sb === 1 && sa === -1) {
        p.grid.set(b.grid);
        p.unknown = 0;
        return 1;
      }
      if (sa === -1 && sb === -1) return -1;
      let changed = false;
      if (sa === -1) {
        p.grid.set(b.grid);
        p.unknown = b.unknown;
        changed = true;
      } else if (sb === -1) {
        p.grid.set(a.grid);
        p.unknown = a.unknown;
        changed = true;
      } else {
        const fixed = [];
        for (const i of unknowns) {
          if (p.grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
            fixed.push(i);
          }
        }
        if (fixed.length > 0) {
          for (const i of fixed) {
            p.grid[i] = a.grid[i];
            p.unknown--;
          }
          const sr = propagate(p, fixed);
          if (sr === -2) return -2;
          if (sr === -1) return -1;
          if (sr === 1) return 1;
          changed = true;
        }
      }
      if (changed) moved = true;
      if (aborted) return -2;
    }
  }
  return 0;
}

function search(p, seeds) {
  const st = probe(p, seeds);
  if (st === -1) return null;
  if (st === -2) return null;
  if (st === 1) return p.grid;
  const line = mostConstrainedLine(p);
  if (!line) return null;
  const c = line.cells[0];
  const pos = line.isRow ? line.idx * p.W + c : c * p.W + line.idx;
  for (const v of [FILLED, EMPTY]) {
    if (aborted) return null;
    const next = { W: p.W, H: p.H, rows: p.rows, cols: p.cols, grid: p.grid.slice(), unknown: p.unknown };
    next.grid[pos] = v;
    next.unknown--;
    const r = search(next, [pos]);
    if (r) return r;
    if (aborted) return null;
  }
  return null;
}

// ================= belief propagation =================
// Weighted forward-backward marginals over a line's block-placement automaton.
// A cell's belief is the product of its row and column messages (log-odds),
// with decimation fixing the most certain cells each round. Validated against
// brute force on 2,000 random lines (marginals) and 3,000 random lines
// (min-flips DP below).

function bpStateLayout(clue) {
  const k = clue.length;
  const off = new Int32Array(k + 1);
  for (let j = 0; j < k; j++) off[j + 1] = off[j] + clue[j] + 1;
  const nstates = off[k] + 1;
  const TERM = off[k];
  // Precompute transitions (the automaton is position-independent): next0[s]
  // / next1[s] is the state after reading a 0 / 1 from state s, or -1.
  // This turns the per-cell transition (a scan over blocks) into a lookup.
  const next0 = new Int32Array(nstates);
  const next1 = new Int32Array(nstates);
  for (let s = 0; s < nstates; s++) {
    if (s === TERM) { next0[s] = TERM; next1[s] = -1; continue; }
    let j = 0;
    while (j < k && off[j + 1] <= s) j++;
    const run = s - off[j];
    if (run === 0) { next0[s] = s; next1[s] = j < k ? off[j] + 1 : -1; }
    else if (run === clue[j]) { next0[s] = j + 1 === k ? TERM : off[j + 1]; next1[s] = -1; }
    else { next0[s] = -1; next1[s] = off[j] + run + 1; }
  }
  return { off, nstates, TERM, next0, next1 };
}

const BP_MAXST = 80;
const bpF = new Float64Array(81 * BP_MAXST);
const bpB = new Float64Array(81 * BP_MAXST);

// Weighted marginals for one line. w0/w1 are the per-cell weights for 0/1
// (from the perpendicular messages); out receives P(cell = 1). Returns the
// partition function (0 when the line is unsatisfiable under the weights).
function bpLineMarginals(clue, lay, n, w0, w1, out) {
  const k = clue.length;
  const { off, TERM, next0, next1 } = lay;
  const ns = lay.nstates;
  const stride = BP_MAXST;
  bpF.fill(0, 0, stride);
  bpF[off[0]] = 1;
  for (let pos = 0; pos < n; pos++) {
    const fb = pos * stride, nb = (pos + 1) * stride;
    bpF.fill(0, nb, nb + ns);
    for (let s = 0; s < ns; s++) {
      const f = bpF[fb + s];
      if (f === 0) continue;
      const n0 = next0[s];
      if (n0 >= 0) bpF[nb + n0] += f * w0[pos];
      const n1 = next1[s];
      if (n1 >= 0) bpF[nb + n1] += f * w1[pos];
    }
    let sum = 0;
    for (let t = 0; t < ns; t++) sum += bpF[nb + t];
    if (sum > 0) { const inv = 1 / sum; for (let t = 0; t < ns; t++) bpF[nb + t] *= inv; }
  }
  const bb = n * stride;
  bpB.fill(0, bb, bb + ns);
  bpB[bb + TERM] = 1;
  if (k > 0) bpB[bb + off[k - 1] + clue[k - 1]] = 1;
  for (let pos = n - 1; pos >= 0; pos--) {
    const cb = pos * stride, nb = (pos + 1) * stride;
    bpB.fill(0, cb, cb + ns);
    for (let s = 0; s < ns; s++) {
      let tot = 0;
      const n0 = next0[s];
      if (n0 >= 0) tot += w0[pos] * bpB[nb + n0];
      const n1 = next1[s];
      if (n1 >= 0) tot += w1[pos] * bpB[nb + n1];
      bpB[cb + s] = tot;
    }
    let sum = 0;
    for (let t = 0; t < ns; t++) sum += bpB[cb + t];
    if (sum > 0) { const inv = 1 / sum; for (let t = 0; t < ns; t++) bpB[cb + t] *= inv; }
  }
  let Z = bpF[n * stride + TERM];
  if (k > 0) Z += bpF[n * stride + off[k - 1] + clue[k - 1]];
  if (!(Z > 0)) return 0;
  for (let pos = 0; pos < n; pos++) {
    const fb = pos * stride, nb = (pos + 1) * stride;
    let p1 = 0, p0 = 0;
    for (let s = 0; s < ns; s++) {
      const f = bpF[fb + s];
      if (f === 0) continue;
      const n0 = next0[s];
      if (n0 >= 0) p0 += f * w0[pos] * bpB[nb + n0];
      const n1 = next1[s];
      if (n1 >= 0) p1 += f * w1[pos] * bpB[nb + n1];
    }
    out[pos] = p1 + p0 > 0 ? p1 / (p1 + p0) : 0.5;
  }
  return Z;
}

const bpClamp = (v, lo, hi) => (v < lo ? lo : v > hi ? hi : v);
const bpLogit = (p) => { p = bpClamp(p, 1e-9, 1 - 1e-9); return Math.log(p / (1 - p)); };
const bpSigmoid = (l) => { if (l >= 0) { const e = Math.exp(-l); return 1 / (1 + e); } const e = Math.exp(l); return e / (1 + e); };

// Run BP with slow decimation and snapshot each round: the decimated FIXED
// set (cells fixed by all earlier rounds' decimation), the round's argmax
// grid, and its min-flips cost. Snapshots are nested (fixed sets only grow).
// Params are the measured configuration: 8 BP iterations per round, damping
// 0.5, decimate the 10% most certain cells per round (slow decimation: the
// fast 30% variant fixes wrong cells early and contradicts, the slow one
// keeps the fixed set correct to much greater depth). Deterministic: index
// tie-breaks.
function bpSnapshots(p) {
  const { W, H, rows, cols } = p;
  const N = W * H;
  const rowLay = rows.map(bpStateLayout);
  const colLay = cols.map(bpStateLayout);
  const lrow = new Float64Array(N);
  const lcol = new Float64Array(N);
  const fixed = new Uint8Array(N); // 0 free, 1 fixed empty, 2 fixed filled
  const w0 = new Float64Array(80);
  const w1 = new Float64Array(80);
  const marg = new Float64Array(80);
  const belief = (i) => bpSigmoid(lrow[i] + lcol[i]);
  let nFixed = 0;
  const snaps = [];
  for (let round = 1; round <= BP_ROUNDS; round++) {
    let contra = false;
    for (let it = 0; it < BP_ITERS && !contra; it++) {
      for (let y = 0; y < H; y++) {
        for (let x = 0; x < W; x++) {
          const i = y * W + x;
          if (fixed[i] === 1) { w0[x] = 1; w1[x] = 0; }
          else if (fixed[i] === 2) { w0[x] = 0; w1[x] = 1; }
          else { const q = bpSigmoid(lcol[i]); w0[x] = 1 - q; w1[x] = q; }
        }
        const Z = bpLineMarginals(rows[y], rowLay[y], W, w0, w1, marg);
        if (Z === 0) { contra = true; break; }
        for (let x = 0; x < W; x++) {
          const i = y * W + x;
          if (fixed[i]) continue;
          const nl = bpClamp(bpLogit(marg[x]) - lcol[i], -30, 30);
          lrow[i] = (1 - BP_DAMPING) * lrow[i] + BP_DAMPING * nl;
        }
      }
      if (contra) break;
      for (let x = 0; x < W; x++) {
        for (let y = 0; y < H; y++) {
          const i = y * W + x;
          if (fixed[i] === 1) { w0[y] = 1; w1[y] = 0; }
          else if (fixed[i] === 2) { w0[y] = 0; w1[y] = 1; }
          else { const q = bpSigmoid(lrow[i]); w0[y] = 1 - q; w1[y] = q; }
        }
        const Z = bpLineMarginals(cols[x], colLay[x], H, w0, w1, marg);
        if (Z === 0) { contra = true; break; }
        for (let y = 0; y < H; y++) {
          const i = y * W + x;
          if (fixed[i]) continue;
          const nl = bpClamp(bpLogit(marg[y]) - lrow[i], -30, 30);
          lcol[i] = (1 - BP_DAMPING) * lcol[i] + BP_DAMPING * nl;
        }
      }
    }
    if (contra) break;
    const grid = new Uint8Array(N);
    for (let i = 0; i < N; i++) grid[i] = fixed[i] ? (fixed[i] === 2 ? 1 : 0) : (belief(i) >= 0.5 ? 1 : 0);
    snaps.push({ round, nFixed, fixed: fixed.slice(), argmaxCost: saGridCost(p, grid), grid });
    const cands = [];
    for (let i = 0; i < N; i++) {
      if (fixed[i]) continue;
      const b = belief(i);
      cands.push([Math.abs(b - 0.5), i, b]);
    }
    cands.sort((a, b) => b[0] - a[0] || a[1] - b[1]);
    const remain = N - nFixed;
    const k = remain <= 120 ? remain : Math.max(1, Math.floor(remain * BP_DECIM));
    for (const [, i, b] of cands.slice(0, k)) { fixed[i] = b >= 0.5 ? 2 : 1; nFixed++; }
    if (nFixed >= N) break;
  }
  return snaps;
}

// ================= min-flips cost + SA repair =================
// Minimum flips to turn a line into a pattern satisfying its clue.
// Validated against brute force on 3,000 random lines (3,000/3,000).
const mfPre1 = new Int32Array(90);
const mfPre0 = new Int32Array(90);
const mfA = new Int32Array(90);
const mfB = new Int32Array(90);
function minFlips(line, n, clue, k) {
  mfPre1[0] = 0; mfPre0[0] = 0;
  for (let i = 0; i < n; i++) { mfPre1[i + 1] = mfPre1[i] + (line[i] === 1 ? 1 : 0); mfPre0[i + 1] = mfPre0[i] + (line[i] === 0 ? 1 : 0); }
  let prev = mfA, cur = mfB;
  for (let i = 0; i <= n; i++) prev[i] = mfPre1[i];
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    cur[0] = 1e9;
    for (let i = 1; i <= n; i++) {
      let best = cur[i - 1] + (line[i - 1] === 1 ? 1 : 0);
      const s = i - len;
      if (s >= 0) {
        const blockCost = mfPre0[i] - mfPre0[s];
        let base;
        if (j === 1) base = mfPre1[s];
        else base = s >= 1 ? prev[s - 1] + (line[s - 1] === 1 ? 1 : 0) : 1e9;
        const cand = base + blockCost;
        if (cand < best) best = cand;
      }
      cur[i] = best;
    }
    const t = prev; prev = cur; cur = t;
  }
  return prev[n];
}

const saBuf = new Uint8Array(80);
function saGridCost(p, grid) {
  let c = 0;
  for (let y = 0; y < p.H; y++) {
    for (let x = 0; x < p.W; x++) saBuf[x] = grid[y * p.W + x];
    c += minFlips(saBuf, p.W, p.rows[y], p.rows[y].length);
  }
  for (let x = 0; x < p.W; x++) {
    for (let y = 0; y < p.H; y++) saBuf[y] = grid[y * p.W + x];
    c += minFlips(saBuf, p.H, p.cols[x], p.cols[x].length);
  }
  return c;
}

// Deterministic RNG (mulberry32) seeded from the instance id.
function makeRng(seed) {
  let a = seed >>> 0;
  return () => {
    a |= 0; a = (a + 0x6D2B79F5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}
function hashId(id) {
  let h = 2166136261 >>> 0;
  for (let i = 0; i < id.length; i++) { h ^= id.charCodeAt(i); h = Math.imul(h, 16777619); }
  return h >>> 0;
}

// ---- line-DP for line-resolve moves (shared scratch; single-threaded) ----
// lnsTab[j*(n+1)+i] = min flips to place the first j blocks in the first i
// cells of the line. randomOptimalPattern backtracks it with random
// tie-breaks into lnsPat, a random min-flips pattern for the line. Verified
// against minFlips on 500 random lines (pattern cost always equals minFlips).
const lnsTab = new Int32Array(81 * 81);
const lnsPre1 = new Int32Array(90);
const lnsPre0 = new Int32Array(90);
const lnsPat = new Uint8Array(80);

function minFlipsTable(line, n, clue) {
  const k = clue.length;
  const W1 = n + 1;
  lnsPre1[0] = 0; lnsPre0[0] = 0;
  for (let i = 0; i < n; i++) {
    lnsPre1[i + 1] = lnsPre1[i] + (line[i] === 1 ? 1 : 0);
    lnsPre0[i + 1] = lnsPre0[i] + (line[i] === 0 ? 1 : 0);
  }
  for (let i = 0; i <= n; i++) lnsTab[i] = lnsPre1[i];
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    lnsTab[j * W1] = 1e9;
    for (let i = 1; i <= n; i++) {
      let best = lnsTab[j * W1 + i - 1] + (line[i - 1] === 1 ? 1 : 0);
      const s = i - len;
      if (s >= 0) {
        const blockCost = lnsPre0[i] - lnsPre0[s];
        let base;
        if (j === 1) base = lnsPre1[s];
        else base = s >= 1 ? lnsTab[(j - 1) * W1 + s - 1] + (line[s - 1] === 1 ? 1 : 0) : 1e9;
        const cand = base + blockCost;
        if (cand < best) best = cand;
      }
      lnsTab[j * W1 + i] = best;
    }
  }
  return lnsTab[k * W1 + n];
}

function randomOptimalPattern(line, n, clue, rand) {
  const k = clue.length;
  for (let i = 0; i < n; i++) lnsPat[i] = 0;
  if (k === 0) return;
  minFlipsTable(line, n, clue);
  const W1 = n + 1;
  let j = k, i = n;
  while (j > 0) {
    // Every visited state has a finite optimal value (the walk starts at the
    // finite optimum and only follows optimal edges), so i never reaches 0
    // while j > 0.
    const skipCost = lnsTab[j * W1 + i - 1] + (line[i - 1] === 1 ? 1 : 0);
    const len = clue[j - 1];
    const s = i - len;
    let placeCost = 1e9;
    if (s >= 0) {
      const blockCost = lnsPre0[i] - lnsPre0[s];
      let base;
      if (j === 1) base = lnsPre1[s];
      else base = s >= 1 ? lnsTab[(j - 1) * W1 + s - 1] + (line[s - 1] === 1 ? 1 : 0) : 1e9;
      placeCost = base + blockCost;
    }
    const cur = lnsTab[j * W1 + i];
    const canSkip = skipCost === cur;
    const canPlace = placeCost === cur;
    let takePlace;
    if (canSkip && canPlace) takePlace = rand() < 0.5;
    else takePlace = canPlace;
    if (takePlace) {
      for (let t = s; t < i; t++) lnsPat[t] = 1;
      if (j === 1) { for (let t = 0; t < s; t++) lnsPat[t] = 0; break; }
      lnsPat[s - 1] = 0;
      i = s - 1; j--;
    } else {
      lnsPat[i - 1] = 0; i--;
    }
  }
  if (j === 0) { for (let t = 0; t < i; t++) lnsPat[t] = 0; }
}

// Large-neighbourhood simulated annealing repair of a full 0/1 grid under
// the min-flips cost. Hot schedule (T 1.0 -> 0.01, geometric). Two move
// types: with probability LNS_LINE_PROB a line-resolve move replaces a whole
// wrong line by a random optimal pattern (this jumps the compensated-pair
// barrier that single flips cannot cross); otherwise a single-cell flip, 70%
// proposed inside a wrong line (the v2 proposal). Returns {grid, cost};
// cost 0 means the grid satisfies every clue. Deterministic: fixed move
// count and seeded RNG.
function lnsRepair(p, startGrid, maxMoves, seed) {
  const { W, H, rows, cols } = p;
  const g = startGrid.slice();
  const rand = makeRng(seed);
  const lineBuf = new Uint8Array(80);
  const rowCost = new Int32Array(H);
  const colCost = new Int32Array(W);
  const wrongR = new Uint8Array(H);
  const wrongC = new Uint8Array(W);
  let nWrongR = 0, nWrongC = 0;
  let total = 0;
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) lineBuf[x] = g[y * W + x];
    rowCost[y] = minFlips(lineBuf, W, rows[y], rows[y].length);
    total += rowCost[y];
    if (rowCost[y] > 0) { wrongR[y] = 1; nWrongR++; }
  }
  for (let x = 0; x < W; x++) {
    for (let y = 0; y < H; y++) lineBuf[y] = g[y * W + x];
    colCost[x] = minFlips(lineBuf, H, cols[x], cols[x].length);
    total += colCost[x];
    if (colCost[x] > 0) { wrongC[x] = 1; nWrongC++; }
  }
  let best = total;
  let bestGrid = g.slice();
  const pickWrong = (flags, n, count) => {
    // pick the k-th set flag (k uniform in [0, count)) by scanning; no allocation.
    let k = (rand() * count) | 0;
    for (let i = 0; i < n; i++) {
      if (flags[i]) { if (k === 0) return i; k--; }
    }
    return 0;
  };
  const rowCostAt = (y) => {
    for (let x = 0; x < W; x++) lineBuf[x] = g[y * W + x];
    return minFlips(lineBuf, W, rows[y], rows[y].length);
  };
  const colCostAt = (x) => {
    for (let y = 0; y < H; y++) lineBuf[y] = g[y * W + x];
    return minFlips(lineBuf, H, cols[x], cols[x].length);
  };
  for (let mv = 0; mv < maxMoves; mv++) {
    if (total === 0) break;
    const T = 1.0 * Math.pow(0.01 / 1.0, mv / maxMoves);
    if (rand() < LNS_LINE_PROB && (nWrongR > 0 || nWrongC > 0)) {
      // ---- line-resolve move ----
      const isRow = nWrongR > 0 && (nWrongC === 0 || rand() < 0.5);
      const cells = [];
      let affR, affC;
      if (isRow) {
        const y = pickWrong(wrongR, H, nWrongR);
        for (let x = 0; x < W; x++) lineBuf[x] = g[y * W + x];
        randomOptimalPattern(lineBuf, W, rows[y], rand);
        for (let x = 0; x < W; x++) if (lnsPat[x] !== g[y * W + x]) cells.push([x, y]);
        affR = [y]; affC = cells.map(([x]) => x);
      } else {
        const x = pickWrong(wrongC, W, nWrongC);
        for (let y = 0; y < H; y++) lineBuf[y] = g[y * W + x];
        randomOptimalPattern(lineBuf, H, cols[x], rand);
        for (let y = 0; y < H; y++) if (lnsPat[y] !== g[y * W + x]) cells.push([x, y]);
        affC = [x]; affR = cells.map(([, y]) => y);
      }
      if (cells.length === 0) continue;
      for (const [x, y] of cells) g[y * W + x] = 1 - g[y * W + x];
      let delta = 0;
      const newR = new Map(), newC = new Map();
      for (const y of affR) { const nc = rowCostAt(y); newR.set(y, nc); delta += nc - rowCost[y]; }
      for (const x of affC) { const nc = colCostAt(x); newC.set(x, nc); delta += nc - colCost[x]; }
      if (delta <= 0 || rand() < Math.exp(-delta / T)) {
        for (const [y, nc] of newR) {
          if (rowCost[y] === 0 && nc > 0) { wrongR[y] = 1; nWrongR++; }
          else if (rowCost[y] > 0 && nc === 0) { wrongR[y] = 0; nWrongR--; }
          rowCost[y] = nc;
        }
        for (const [x, nc] of newC) {
          if (colCost[x] === 0 && nc > 0) { wrongC[x] = 1; nWrongC++; }
          else if (colCost[x] > 0 && nc === 0) { wrongC[x] = 0; nWrongC--; }
          colCost[x] = nc;
        }
        total += delta;
        if (total < best) { best = total; bestGrid = g.slice(); }
      } else {
        for (const [x, y] of cells) g[y * W + x] = 1 - g[y * W + x];
      }
    } else {
      // ---- single-flip move (v2 SA proposal) ----
      let x, y;
      if (rand() < 0.7 && (nWrongR > 0 || nWrongC > 0)) {
        if (rand() < 0.5 && nWrongR > 0) {
          y = pickWrong(wrongR, H, nWrongR);
          x = (rand() * W) | 0;
        } else if (nWrongC > 0) {
          x = pickWrong(wrongC, W, nWrongC);
          y = (rand() * H) | 0;
        } else { x = (rand() * W) | 0; y = (rand() * H) | 0; }
      } else { x = (rand() * W) | 0; y = (rand() * H) | 0; }
      const cell = y * W + x;
      const old = g[cell];
      g[cell] = 1 - old;
      const nr = rowCostAt(y);
      const nc = colCostAt(x);
      const delta = (nr - rowCost[y]) + (nc - colCost[x]);
      if (delta <= 0 || rand() < Math.exp(-delta / T)) {
        if (rowCost[y] === 0 && nr > 0) { wrongR[y] = 1; nWrongR++; }
        else if (rowCost[y] > 0 && nr === 0) { wrongR[y] = 0; nWrongR--; }
        if (colCost[x] === 0 && nc > 0) { wrongC[x] = 1; nWrongC++; }
        else if (colCost[x] > 0 && nc === 0) { wrongC[x] = 0; nWrongC--; }
        rowCost[y] = nr; colCost[x] = nc; total += delta;
        if (total < best) { best = total; bestGrid = g.slice(); }
      } else {
        g[cell] = old;
      }
    }
  }
  return { grid: bestGrid, cost: best };
}

// Convert a 0/1 grid to the puzzle's FILLED/EMPTY grid.
function solved01(p, g01) {
  const grid = new Uint8Array(p.W * p.H);
  for (let i = 0; i < p.W * p.H; i++) grid[i] = g01[i] === 1 ? FILLED : EMPTY;
  return grid;
}

// ================= hybrid solve =================
// Exact engine first (it solves the 15–50 tiers). On a big instance the exact
// engine is nearly useless (line solving settles ~2 cells), so only a cheap
// propagate check runs (it catches an unusually easy instance); then
// BP-guided DFS takes over: BP slow-decimation snapshots are tried
// deepest-first (the deepest snapshots solve cheapest), each with a tapered
// line-solve budget drawn from the instance's work pool. If every snapshot
// fails, LNS-SA repairs the best BP argmax grid as a fallback. Returns a
// solved grid (FILLED/EMPTY values) or, when everything fails, the partial
// grid (unknowns render as '.' — still a well-formed answer).
function solvePuzzle(p, id) {
  aborted = false;
  const cells = p.W * p.H;
  if (cells > 2600) {
    const st = propagate(p);
    if (st === 1) return p.grid;
    const snaps = bpSnapshots(p);
    if (snaps.length > 0) {
      const byRound = new Map(snaps.map((s) => [s.round, s]));
      for (const round of DFS_ROUNDS) {
        const snap = byRound.get(round);
        if (!snap || snap.nFixed === 0) continue;
        if (work >= workLimit) break;
        // Fresh puzzle with the snapshot's fixed cells pre-applied.
        const q = makePuzzle(p.W, p.H, p.rows, p.cols);
        for (let i = 0; i < cells; i++) {
          if (snap.fixed[i] === 1) { q.grid[i] = EMPTY; q.unknown--; }
          else if (snap.fixed[i] === 2) { q.grid[i] = FILLED; q.unknown--; }
        }
        // Validate lines the snapshot already filled completely: propagate()
        // never queues a 0-unknown line, so a contradictory pre-fixed line
        // would otherwise go unnoticed and the search would burn its whole
        // budget on an UNSAT snapshot. Cheap (~W+H line solves, once).
        let bad = false;
        for (let y = 0; y < q.H && !bad; y++) {
          if (rowUnknowns(q, y) === 0) {
            getRow(q, y, lineIn);
            for (let x = 0; x < q.W; x++) lineOut[x] = lineIn[x];
            if (solveLine(lineIn, q.W, q.rows[y], q.rows[y].length, lineOut) < 0) bad = true;
          }
        }
        for (let x = 0; x < q.W && !bad; x++) {
          if (colUnknowns(q, x) === 0) {
            getCol(q, x, lineIn);
            for (let y = 0; y < q.H; y++) lineOut[y] = lineIn[y];
            if (solveLine(lineIn, q.H, q.cols[x], q.cols[x].length, lineOut) < 0) bad = true;
          }
        }
        if (bad) { aborted = false; continue; }
        const savedLimit = workLimit;
        workLimit = Math.min(workLimit, work + dfsBudgetForRound(round));
        aborted = false;
        const res = search(q);
        workLimit = savedLimit;
        aborted = false;
        if (res) return res;
      }
      // LNS fallback from the best argmax grid over all snapshots.
      let bpGrid = null, bpCost = Infinity;
      for (const s of snaps) if (s.argmaxCost < bpCost) { bpCost = s.argmaxCost; bpGrid = s.grid; }
      if (bpGrid) {
        let best = null;
        for (let r = 0; r < LNS_RESTARTS; r++) {
          const seed = (hashId(id) ^ Math.imul(r + 1, 0x9e3779b9)) >>> 0;
          const res = lnsRepair(p, bpGrid, LNS_MOVES, seed);
          if (!best || res.cost < best.cost) best = res;
          if (best.cost === 0) break;
        }
        if (best && best.cost === 0) return solved01(p, best.grid);
      }
    }
    return p.grid;
  }
  const solved = search(p);
  return solved || p.grid;
}

function parsePuzzle(text) {
  const lines = text.split('\n');
  const [W, H] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (s) => {
    const t = (s || '').trim();
    if (t === '' || t === '0') return [];
    return t.split(/\s+/).map(Number);
  };
  const rows = [];
  const cols = [];
  for (let y = 0; y < H; y++) rows.push(clue(lines[1 + y]));
  for (let x = 0; x < W; x++) cols.push(clue(lines[1 + H + x]));
  return makePuzzle(W, H, rows, cols);
}

function gridText(p, grid) {
  const out = [];
  for (let y = 0; y < p.H; y++) {
    let s = '';
    for (let x = 0; x < p.W; x++) s += grid[y * p.W + x] === FILLED ? '#' : '.';
    out.push(s);
  }
  return out.join('\n') + '\n';
}

const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(IN).sort();
ids.forEach((id) => {
  const puzzle = parsePuzzle(readFileSync(join(IN, id, 'puzzle.txt'), 'utf8'));
  workLimit = work + Math.max(1000, Math.min(instanceCap(puzzle), TOTAL_WORK - work));
  const grid = solvePuzzle(puzzle, id);
  mkdirSync(join(OUT, id), { recursive: true });
  writeFileSync(join(OUT, id, 'solution.txt'), gridText(puzzle, grid));
});
