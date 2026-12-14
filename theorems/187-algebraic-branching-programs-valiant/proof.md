# Proof of Theorem 187: Algebraic Branching Programs (ABPs) & Valiant's Formula-to-ABP Simulation

## 1. Theorem Statements

We formalize layered/acyclic Algebraic Branching Programs over an arbitrary commutative ring and algebraic formulas, proving series composition (`evalABP_series`), parallel composition (`evalABP_parallel`), exact formula-to-ABP semantic equivalence (`valiant_formula_to_abp_correct`), and the linear vertex bound (`valiant_formula_to_abp_size`).

## 2. Proof Architecture

- Recursively compiling constants/variables into 2-vertex single edges, additions into parallel `s`-`t` merges, and multiplications into series concatenations yields exact path-sum equality with size bounded linearly by formula size.
- All definitions and proofs are self-contained in [`Theorem.lean`](Theorem.lean) using pure Lean 4 (`leanprover/lean4:v4.36.0`) with zero external dependencies, zero Mathlib, and zero `sorry`.
