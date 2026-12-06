# Rubik's Cube Solver — make.fun

A from-scratch two-phase (Kociemba-style) Rubik's Cube solver in TypeScript,
written for the make.fun bounty `rubiks-cube-solver-01-run-20261206`
("Build the best Rubik's Cube solver, 6 December 2026").

## How it works

- `main.ts` reads `/input/<id>/cube.txt` (54-character Kociemba facelet string)
  and writes `/output/<id>/solution.txt` (space-separated half-turn-metric moves).
- Phase 1 reduces the cube to subgroup G1 (all pieces oriented, UD-slice edges
  in the middle slice) with IDA* over twist/flip/slice coordinates, using
  pruning tables generated at runtime.
- Phase 2 solves inside G1 with IDA* over corner/edge/slice permutations,
  again with runtime-generated pruning tables.
- The same cube is solved under all 24 whole-cube rotations and from both
  sides (cube and its inverse); the shortest total wins.
- Search budgets are node counts, never wall-clock, so two runs are
  byte-identical. No network, no installed dependencies, no shipped lookup
  data — every table is derived from the move definitions at startup.

## Local test

```sh
node main.ts   # with /input and /output prepared, e.g. by grade-local
```
