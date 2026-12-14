# Proof of Theorem 185: Constant-Depth Threshold Circuits (TC⁰): Symmetric Functions & PARITY via Majority Gates

## 1. Theorem Statements

We formalize depth-2 linear threshold circuits over `{0, 1}^n`, proving exact indicator construction (`exactWeight_depth2_threshold`), universal symmetric-function simulation (`symmetric_in_depth2_tc0`), and explicit depth-2 polynomial-size threshold circuits for `PARITY_n` (`parity_in_depth2_tc0`).

## 2. Proof Architecture

- Each Hamming weight `k` is isolated by the difference of two threshold gates `[wt(x) >= k]` and `[wt(x) >= k + 1]`; summing over the accepting weight profile yields a depth-2 threshold circuit for every symmetric function.
- All definitions and proofs are self-contained in [`Theorem.lean`](Theorem.lean) using pure Lean 4 (`leanprover/lean4:v4.36.0`) with zero external dependencies, zero Mathlib, and zero `sorry`.
