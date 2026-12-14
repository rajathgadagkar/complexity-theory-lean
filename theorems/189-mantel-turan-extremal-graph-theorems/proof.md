# Proof of Theorem 189: Mantel's & Turán's Extremal Graph Theorems

## 1. Theorem Statements

We formalize finite simple graphs, triangle-freeness, and `K_{r+1}`-freeness, proving Mantel's Theorem (`mantel_theorem`: `4 * edgeCount <= n * n`) and Turán's Theorem (`turan_theorem`: `2 * r * edgeCount <= (r - 1) * n * n` for every `K_{r+1}`-free graph on `n` vertices).

## 2. Proof Architecture

- Mantel follows directly from summing `deg(u) + deg(v) <= n` over edges via Cauchy–Schwarz; Turán is proved by induction on `r` splitting vertices into the maximum-degree neighborhood `N(v)` (which is `K_r`-free) and its complement.
- All definitions and proofs are self-contained in [`Theorem.lean`](Theorem.lean) using pure Lean 4 (`leanprover/lean4:v4.36.0`) with zero external dependencies, zero Mathlib, and zero `sorry`.
