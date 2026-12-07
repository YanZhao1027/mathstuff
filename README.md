# Math notes

## Papers

- **An Elementary Closed Form for the Terminal Square of a Grid Walk with Random Walls** — Molin and GPT 6.2. [English PDF](wall-grid/paper.pdf) · [中文 PDF](wall-grid/random-wall-grid-zh.pdf) · [LaTeX source](wall-grid/paper.tex) · [Lean 4 formalization](wall-grid/GridWalls.lean)

The Lean file checks the wall-selection fibers, availability of two open edges
in padded rounds, persistence of a stopped state, uniqueness of the state
sequence for a given choice record, and recovery of exact counts by reduction
modulo the base minus one. It uses Lean's standard library. Run
`lean wall-grid/GridWalls.lean` with Lean 4.19.0. The concrete
bitwise validator and the final probability identity remain in the paper.
