# Proof of Theorem 179: Fine-Grained 3-SUM Reductions (3-SUM ↔ 3-Array 3-SUM ↔ Target-Sum)

## 1. Theorem Statements

We formalize exact integer-arithmetic fine-grained reductions between 3-SUM, 3-Array 3-SUM, and Target-Sum: `threeSum_iff_threeArray` (exact equivalence via disjoint high-order tag offsets), `targetSum_iff_threeArray_zero` (exact shift reduction), and `threeArray_reduction_size` (exact linear instance-size preservation).

## 2. Proof Architecture

- Tagging the three arrays with modularly separated residue offsets (`8*a + 1`, `8*b + 2`, `8*c - 3`) prevents cross-array false positives while preserving linear array size.
- All definitions and proofs are self-contained in [`Theorem.lean`](Theorem.lean) using pure Lean 4 (`leanprover/lean4:v4.36.0`) with zero external dependencies, zero Mathlib, and zero `sorry`.
