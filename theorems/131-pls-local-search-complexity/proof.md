# Theorem 131: Johnson–Papadimitriou–Yannakakis PLS & Local Search Complexity (1988)

## Overview

In 1988, David S. Johnson, Christos H. Papadimitriou, and Mihalis Yannakakis introduced the complexity class **PLS** (*Polynomial Local Search*) to capture total search problems solvable by local improvement heuristics. A PLS instance consists of a finite set of feasible solutions equipped with an integer cost function and a neighborhood relation: every instance admits a local optimum, yet finding one can require exponentially many local improvement steps.

## Formalized Results (`Theorem.lean`)

1. **Existence of a Local Optimum (`pls_local_optimum_exists`)**: For any finite nonempty PLS problem `P` on `Fin (N + 1)`, there exists a feasible solution `s` that is a local optimum (`∀ s', P.neighbor s s' → P.cost s' ≤ P.cost s`). The proof uses strong induction on the finite upper bound `M` of costs over `Fin (N + 1)`: if `s` is not locally optimal, it moves to a strictly higher-cost neighbor `s'`, which can occur at most `M - P.cost s` times.
2. **PLS-Reduction Soundness (`pls_reduction_sound`)**: A PLS-reduction `(f, g)` between `P₁` and `P₂` maps solutions `s₂` of `P₂` back via `g s₂` such that every local optimum of `P₂` maps to a local optimum of `P₁`. This directly establishes the closure of PLS under PLS-reductions and the foundation of PLS-completeness.
3. **Weighted Local Max-Cut Totality (`local_max_cut_exists`)**: Instantiates the general PLS framework on weighted graphs with 1-flip neighborhoods (flipping a single vertex across the cut), proving that every finite weighted graph admits a locally optimal cut where no single-vertex flip increases the cut weight.

## Proof Strategy

- Define `PLSProblem N` with `cost : Fin (N + 1) → Nat` and `neighbor : Fin (N + 1) → Fin (N + 1) → Prop`.
- Prove `exists_max_cost` over `List.finRange (N + 1)` to obtain an explicit upper bound `M` on all solution costs.
- Run strong induction on `k = M - P.cost s`: either `s` is locally optimal, or there exists a neighbor `s'` with `P.cost s < P.cost s' ≤ M`, strictly decreasing `M - P.cost s' < k`.
- Instantiate `PLSProblem` on `BitCut n` (`Fin (2^n)`) with symmetric edge weights and single-bit flip neighborhoods to derive `local_max_cut_exists`.
