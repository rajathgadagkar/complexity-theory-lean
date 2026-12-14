# Proof of Theorem 183: Hall's Marriage Theorem & König's Bipartite Matching–Vertex Cover Duality

## 1. Theorem Statements

We formalize bipartite graphs, matchings, and vertex covers, proving Hall's Necessity (`hall_necessity`), Hall's Marriage Theorem (`hall_marriage_theorem`: `|N(S)| >= |S|` for all subsets `S` implies a left-saturating matching), König Weak Duality (`konig_weak_duality`), and König's Min-Max Theorem (`konig_bipartite_duality`).

## 2. Proof Architecture

- Augmenting-path alternating-tree exploration either extends a matching by one edge or produces a tight subset violating Hall's condition (for Hall) and an exact minimum vertex cover of size `|M|` (for König).
- All definitions and proofs are self-contained in [`Theorem.lean`](Theorem.lean) using pure Lean 4 (`leanprover/lean4:v4.36.0`) with zero external dependencies, zero Mathlib, and zero `sorry`.
