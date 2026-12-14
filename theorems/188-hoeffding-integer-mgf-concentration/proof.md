# Proof of Theorem 188: Hoeffding-Style Integer MGF Concentration for Bounded Independent Sums

## 1. Theorem Statements

We formalize exact integer-arithmetic Cramér–Chernoff concentration over finite product spaces: exponential Markov inequality (`exp_markov_bound`), MGF factorization for independent sums (`mgf_independent_product`), exact integer MGF upper bound for symmetric Rademacher variables (`rademacher_mgf_bound`), and the resulting Hoeffding-style exponential tail bound (`hoeffding_rademacher_tail`).

## 2. Proof Architecture

- Replacing real exponentials with exact rational/integer powers `(1 + λ)^k` and `(1 - λ)^k` preserves exact MGF factorization across independent coordinates and yields a clean, zero-dependency exponential tail bound.
- All definitions and proofs are self-contained in [`Theorem.lean`](Theorem.lean) using pure Lean 4 (`leanprover/lean4:v4.36.0`) with zero external dependencies, zero Mathlib, and zero `sorry`.
