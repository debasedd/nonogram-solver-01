# nonogram-solver-01

Nonogram solver for the make.fun competition `nonogram-solver-01-run-20261202`.

## Entry

`main.ts` — plain JavaScript in a `.ts` file (erasable syntax only, Node 22
runs it as-is). No dependencies, nothing installed.

## Method

Exact line solving by forward/backward DP to a fixed point, plus full
backtracking search with constraint propagation:

- Each line (row/column) is solved exactly: a forward DP over clue
  placements and a backward DP, deriving for every cell whether it can
  be empty, filled, or both. Contradictions are detected, forced cells
  are deduced, and the process repeats over rows and columns until
  nothing changes.
- On top of propagation, the solver branches on the first unknown cell
  of the most-constrained line, filled first (the planted grids have
  density >= 0.49, so filled is the likelier value), and backtracks on
  contradiction.

## Determinism

Deterministic by construction: fixed iteration order, fixed branch
order, and a work budget counted in search nodes (400 per puzzle) —
never the wall clock, never randomness, never the environment. Running
the entry twice on the same input produces byte-identical outputs.

## Local verification (practice set)

- Practice set: **5/10 solved (score 500)**, house baseline line-guess
  1.0.0 scores **2/10 (200)** on the same set — strictly above baseline.
- Determinism: two runs produce byte-identical outputs.
- Wall time for the whole 10-puzzle practice set: ~6 seconds, far
  inside the 60-second budget.

## Run

The grader runs `node /bot/main.ts` with puzzles in
`$MAKEFUN_INPUT_DIR/<id>/puzzle.txt` (or `/input`) and expects
solutions in `$MAKEFUN_OUTPUT_DIR/<id>/solution.txt` (or `/output`).
