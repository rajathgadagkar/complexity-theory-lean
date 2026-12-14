# Proof of Theorem 184: Monotone Karchmer–Wigderson Games (Monotone Formula Depth = Monotone KW Communication)

## 1. Theorem Statements

We formalize monotone Boolean formulas and deterministic monotone Karchmer–Wigderson communication protocols, proving both directions of the exact depth-communication equivalence: `monotone_formula_to_kw_protocol` (depth-`d` formula yields `d`-round protocol) and `kw_protocol_to_monotone_formula` (`d`-round protocol yields depth-`d` formula), combined in `monotone_karchmer_wigderson_equivalence`.

## 2. Proof Architecture

- Structural induction translates AND/OR gates into Bob/Alice single-bit messages preserving `(f(x)=1, f(y)=0)`, and conversely compiles each protocol node into a monotone AND/OR gate with exact depth preservation.
- All definitions and proofs are self-contained in [`Theorem.lean`](Theorem.lean) using pure Lean 4 (`leanprover/lean4:v4.36.0`) with zero external dependencies, zero Mathlib, and zero `sorry`.
