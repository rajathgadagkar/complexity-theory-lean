# Proof of Theorem 197: DPLL Soundness, Completeness & Equivalence to Tree-Like Resolution

## 1. Theorem Statements

We formalize CNF formulas, tree-like resolution derivations, and the DPLL procedure with unit propagation and branching, proving Resolution Soundness (`resTree_sound`), DPLL Soundness (`dpll_sound`), constructive Resolution Refutation Extraction (`dpll_unsat_extracts_resolution`), and full 3-way equivalence (`dpll_complete_iff_sat`: DPLL returns `none` iff `F` is UNSAT iff `F` has a tree-like resolution refutation).

## 2. Proof Architecture

- Lifting resolution trees across variable restrictions turns each unit-propagation step into a resolution with the unit axiom and each branching step into a resolution combining the `v = true` and `v = false` refutations.
- All definitions and proofs are self-contained in [`Theorem.lean`](Theorem.lean) using pure Lean 4 (`leanprover/lean4:v4.36.0`) with zero external dependencies, zero Mathlib, and zero `sorry`.
