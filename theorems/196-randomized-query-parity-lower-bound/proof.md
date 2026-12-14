# Proof of Theorem 196: Randomized Query Complexity Lower Bound for PARITY (Yao's Minimax Core)

## 1. Theorem Statements

We formalize Boolean decision trees, `PARITY_n`, and finite randomized query algorithms, proving that every deterministic decision tree of depth `< n` errs on exact half of `{0, 1}^n` (`parity_shallow_tree_half_error`: `2 * errCount = 2^n`) and Yao's Minimax Lower Bound (`yao_minimax_randomized_parity_lower_bound`: every randomized algorithm of depth `< n` has an input with error rate `>= 1/2`).

## 2. Proof Architecture

- Flipping the first unqueried coordinate `freeVar(x)` defines a fixed-point-free involution on `{0, 1}^n` that preserves the tree's output while flipping `PARITY_n`; double-counting across trees and inputs yields Yao's minimax bound.
- All definitions and proofs are self-contained in [`Theorem.lean`](Theorem.lean) using pure Lean 4 (`leanprover/lean4:v4.36.0`) with zero external dependencies, zero Mathlib, and zero `sorry`.
