# Proof of Theorem 192: Pedersen Commitment Scheme (Perfect Hiding & Discrete-Log Binding)

## 1. Theorem Statements

We formalize prime-order cyclic groups and Pedersen commitments, proving Unique Randomness (`pedersen_unique_randomness`), Information-Theoretic Perfect Hiding (`pedersen_perfect_hiding`: every commitment value is hit by exactly one randomness `r` for every message `m`), and Discrete-Log Binding Extraction (`pedersen_binding_extracts_dlog`: any opening collision `(m₁, r₁) != (m₂, r₂)` explicitly extracts `x` with `h = g^x`).

## 2. Proof Architecture

- Invertibility modulo prime `q` yields both the unique randomness `r` for any `(m, C)` (perfect hiding) and the exact discrete logarithm `x = (m₁ - m₂) * (r₂ - r₁)⁻¹ mod q` from any binding collision.
- All definitions and proofs are self-contained in [`Theorem.lean`](Theorem.lean) using pure Lean 4 (`leanprover/lean4:v4.36.0`) with zero external dependencies, zero Mathlib, and zero `sorry`.
