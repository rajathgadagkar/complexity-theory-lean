# Proof of Theorem 191: Carter–Wegman 2-Universal Hashing & Expected Collision Bound

## 1. Theorem Statements

We formalize abstract 2-universal hash families and the concrete Carter–Wegman prime family, proving the Expected Collision Bound (`expected_collisions_bound`), the FKS Collision-Free Key Existence Lemma (`exists_injective_hash_when_small`), and 2-universality of `h_{a,b}` (`cw_prime_is_2universal`).

## 2. Proof Architecture

- For distinct `x, y ∈ Fin p`, the map `(a, b) ↦ (ax+b mod p, ay+b mod p)` injects `cwKeys p` into distinct pairs `r != s`, and each fixed `r` has at most `(p - 1) / m` distinct residues `s` with `s ≡ r (mod m)`.
- All definitions and proofs are self-contained in [`Theorem.lean`](Theorem.lean) using pure Lean 4 (`leanprover/lean4:v4.36.0`) with zero external dependencies, zero Mathlib, and zero `sorry`.
