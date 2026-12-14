# Proof of Theorem 186: Alon's Combinatorial Nullstellensatz (Non-Vanishing Theorem on Finite Grids)

## 1. Theorem Statements

We formalize abstract integral domains and sparse multivariate polynomials (`MPoly R n`), proving univariate non-vanishing (`univariate_nonvanishing`: a nonzero degree-`d` polynomial cannot vanish on `d + 1` distinct points) and Alon's full Multivariate Non-Vanishing Theorem (`alon_combinatorial_nullstellensatz`).

## 2. Proof Architecture

- Univariate root factoring over an integral domain bounds the number of roots by the degree; induction on the number of variables `n` decomposes `f` by powers of `x_0`, using the leading coefficient's inductive non-vanishing point to yield a nonzero univariate slice.
- All definitions and proofs are self-contained in [`Theorem.lean`](Theorem.lean) using pure Lean 4 (`leanprover/lean4:v4.36.0`) with zero external dependencies, zero Mathlib, and zero `sorry`.
