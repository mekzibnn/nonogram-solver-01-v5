# nonogram-solver-01 v5

[![make.fun competition](https://img.shields.io/badge/make.fun-nonogram--solver--01-7c3aed)](https://make.fun/c/nonogram-solver-01-run-20261202)
[![practice score](https://img.shields.io/badge/practice-1000000%2F1000000-brightgreen)](https://make.fun/c/nonogram-solver-01-run-20261202)
[![reward](https://img.shields.io/badge/reward-%24150-gold)](https://make.fun/c/nonogram-solver-01-run-20261202)

A nonogram solver for [nonogram-solver-01-run-20261202](https://make.fun/c/nonogram-solver-01-run-20261202)
($150, closes 4 December 2026 19:00 WIB). One program answers all 10 instances
of a set in a single run.

## Method

Hybrid — an exact engine for the constrained tiers, belief propagation plus
BP-guided DFS for the loose 60–70 tier, LNS-SA repair as fallback:

- **Exact line solving**: forward/backward DP over block placements settles
  every cell all valid placements agree on (and reports contradiction).
- **Propagation** to a fixed point over rows and columns, with a dirty-line
  queue; one-cell trials seed only their row and column, so trials stay cheap.
- **Full probing** (à la LalaFrogKK): every unknown cell tried both ways; a
  value that contradicts is ruled out, and the cells both trials agree on are
  forced.
- **Depth-first search** with probing at every node, branching on the first
  unknown cell of the most constrained line, filled first.
- **Belief propagation (BP)**: weighted forward-backward marginals over each
  line's block-placement automaton, with slow decimation fixing the most
  certain cells each round (8 iterations/round, damping 0.5, 10% decimated
  per round, 12 rounds). BP marginals and the min-flips DP were each
  validated against brute force (2,000/2,000 and 3,000/3,000 random lines).
- **BP-guided DFS** (new in v5, the breakthrough): snapshot the BP grid at
  every decimation round, pre-fix the snapshot's most-certain cells, then run
  the exact DFS (with probing) on the reduced puzzle, deepest snapshot first
  (r12 down to r4) with tapered work budgets (60k line solves for r9–r12,
  80k for r7–r8, 120k for r5–r6, 150k for r4). The 60–70 tier is loose —
  line solving settles ~2 of 4,026 cells and probing fixes ~1 cell per pass
  — but BP's most-certain cells are (measured) almost always right, so the
  reduced puzzle is small enough for exact search. Every snapshot's
  fully-filled lines are validated once before searching; a contradictory
  pre-fixed line means an UNSAT snapshot and is skipped instead of burning
  the budget. Measured work to solve at r12: i007 3,574 / i008 28,397 /
  i009 46,494 / i010 31,008 line solves.
- **LNS-SA repair** (fallback only): from the best BP argmax grid, a hot
  schedule (T 1.0 → 0.01) with two move types — 60% line-resolve moves that
  replace a whole wrong line by a random optimal pattern (a min-flips DP
  backtrack with random tie-breaks, validated 500/500 against minFlips),
  40% single-cell flips, 70% of those inside a wrong line. Two restarts
  (25,000 moves each, seeds from the instance id), best kept. v3's hot
  LNS-SA reached min-flips cost 2/4/4 on i008/i009/i010; v5's experiments
  showed every repair variant stalls there (more restarts: 0/20 hit 0;
  reheating: still 2; BP variants: still 2; perturbed starts: worse;
  line-Gibbs greedy: 6; exact residual DFS / T-join: fail on all six
  distinct cost-2 grids), because near-valid grids are Hamming-far (>12
  flips) from any solution. The residual DFS and T-join finishers from v3
  are REMOVED: they never closed a residual in measurement, and one cost-2
  grid made the finisher run 182 s (a timeout hazard on the scored set).

**Soundness fix (found in v5, 3 Dec, before the first grade-local):** the
v1–v3 exact engine was UNSOUND — `search()` returned a cost-2 grid for i009
as "solved" (all rows valid, cols c40/c49 off by 1). Root cause in
`propagate()`: lines with 0 unknowns were never `solveLine`-validated (the
seedless queue skipped them AND the loop `continue`d past them), and an early
`return 1` when unknown hit 0 left queued lines unvalidated, so a DFS trial
that filled a line's last cell with the wrong value was never caught. Fix:
(1) validate every dequeued line, including fully-set ones; (2) no early
return — drain the stack before reporting solved; (3) `search()` seeds
`probe()` with the trial position so the trial's row/col are queued even
when now fully set; (4) each BP-guided attempt validates the snapshot's
fully-filled lines once before searching. Every "SOLVED" claim in v5 was
re-measured with the fixed engine and each returned grid independently
cost-verified (cost 0).

Deterministic by construction: the exact budget counts line solves, the BP
is a fixed number of iterations with index tie-breaks, the DFS attempts are
capped by line-solve counts, and the LNS runs a fixed number of moves from a
seeded RNG (seeded from the instance id — never the wall clock). Two
executions are byte-identical. Every instance always gets a well-formed
answer grid, even if a budget runs out.

## Practice set (kit)

| instance | size | result |
|----------|------|--------|
| i001 | 22×17 | solved (exact) |
| i002 | 23×20 | solved (exact) |
| i003 | 30×24 | solved (exact) |
| i004 | 26×21 | solved (exact) |
| i005 | 44×43 | solved (exact) |
| i006 | 49×40 | solved (exact) |
| i007 | 61×66 | solved (BP-guided DFS, r12, 3,574 work) |
| i008 | 60×67 | solved (BP-guided DFS, r12, 28,397 work) |
| i009 | 65×69 | solved (BP-guided DFS, r12, 46,494 work) |
| i010 | 65×68 | solved (BP-guided DFS, r12, 31,008 work) |

Practice score **1,000,000 / 1,000,000** (v3: 700,000; v2: 700,000;
v1: 600,000; house baseline line-guess 1.0.0 scores 200,000 on the same
set), confirmed by `grade-local` (result_sha256
`39d94759922bc149384eed6565c30e69fb1592bd0bed2c671c5d788d0787ef24`,
executions 14.2 s / 20.0 s of the 60 s wall budget, L1 "reproduced byte for
byte", eligible ranked/prize yes). Residual min-flips cost on every
instance: **0**. Note the scored set is a fresh draw from drand round
34527612 and may differ in difficulty from practice; the per-instance work
pool (200k) and the global pool (500k line solves) bound the worst case,
and every snapshot attempt that fails falls back to shallower snapshots and
then to LNS-SA, so a harder instance degrades to a near-valid grid rather
than to nothing.

## Run

```sh
mkdir -p out && MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

`main.ts` is plain JavaScript (no TypeScript syntax) at the repository root and
runs on Node 22 as `node /bot/main.ts`. It reads `/input/<id>/puzzle.txt` and
writes `/output/<id>/solution.txt`. One run answers the whole set in ~13 s
wall (~8.5 s CPU) direct, well under the 60 s wall budget on one CPU.
Entry size: 46,763 bytes over 3 files (main.ts 38,740 bytes + README +
LICENSE), far under the 1 MiB limit.

## License

MIT — see [LICENSE](LICENSE).
