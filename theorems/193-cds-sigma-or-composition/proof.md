# Proof of Theorem 193: Cramer–Damgård–Schoenmakers (CDS) OR-Composition of Sigma Protocols

## 1. Theorem Statements

We formalize abstract Sigma protocols and the CDS OR-composition, proving Left and Right Completeness (`cds_or_completeness_left`, `cds_or_completeness_right`), 2-Transcript Special Soundness (`cds_or_special_soundness`), Honest-Verifier Zero-Knowledge (`cds_or_hvzk_simulator_valid`), and Perfect Witness Indistinguishability (`cds_or_witness_indistinguishability`).

## 2. Proof Architecture

- The real prover simulates the unknown branch with a random challenge `e_{1-b}` and solves the real branch for `e_b = e ⊕ e_{1-b}`; in any two accepting transcripts with `e != e'`, at least one branch has distinct challenges, allowing extraction.
- All definitions and proofs are self-contained in [`Theorem.lean`](Theorem.lean) using pure Lean 4 (`leanprover/lean4:v4.36.0`) with zero external dependencies, zero Mathlib, and zero `sorry`.
