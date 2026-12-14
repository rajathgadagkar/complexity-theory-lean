# Proof of Theorem 190: Ramsey's Theorem & the Erdős–Szekeres Binomial Upper Bound

## 1. Theorem Statements

We formalize 2-edge-colorings of `Fin n`, monochromatic cliques, and binomial coefficients, proving the pigeonhole neighborhood recurrence (`ramsey_recurrence`) and the full Erdős–Szekeres Ramsey Theorem (`ramsey_erdos_szekeres_bound`: every 2-coloring of `Fin (choose (s + t - 2) (s - 1))` contains either a red `s`-clique or a blue `t`-clique).

## 2. Proof Architecture

- Double induction on `s + t` picks a pivot vertex and applies the pigeonhole principle to its red and blue neighborhoods, using Pascal's identity `C(s+t-2, s-1) = C(s+t-3, s-2) + C(s+t-3, s-1)` to recurse on the larger color class.
- All definitions and proofs are self-contained in [`Theorem.lean`](Theorem.lean) using pure Lean 4 (`leanprover/lean4:v4.36.0`) with zero external dependencies, zero Mathlib, and zero `sorry`.
