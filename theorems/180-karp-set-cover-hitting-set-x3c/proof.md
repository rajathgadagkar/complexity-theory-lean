# Proof of Theorem 180: Karp's Set Cover, Hitting Set Duality & Exact Cover Reductions

## 1. Theorem Statements

We formalize exact bidirectional reductions connecting hypergraph covering problems: Set Cover ↔ Hitting Set hypergraph transpose duality (`setCover_iff_hittingSet_dual`), Vertex Cover → Set Cover (`vertexCover_iff_setCover`), and Exact Cover by 3-Sets → Set Cover at the tight threshold `k = n/3` (`x3c_iff_setCover_exact`).

## 2. Proof Architecture

- Incidence transposition maps sets to elements and elements to star-sets, while cardinality counting on 3-element subsets forces any `n/3`-set cover of an `n`-element universe to be pairwise disjoint.
- All definitions and proofs are self-contained in [`Theorem.lean`](Theorem.lean) using pure Lean 4 (`leanprover/lean4:v4.36.0`) with zero external dependencies, zero Mathlib, and zero `sorry`.
