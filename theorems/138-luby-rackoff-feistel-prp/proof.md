# Theorem 138: Luby–Rackoff Feistel Construction (PRP from PRF, 1988)

## Overview

In 1988, Michael Luby and Charles Rackoff proved that a 3-round Feistel network instantiated with three independent pseudorandom functions (PRFs) $(F_1, F_2, F_3)$ on $n$-bit halves yields a pseudorandom permutation (PRP) on $2n$-bit blocks, with distinguishing advantage bounded by $O(q^2 / 2^n)$ against any $q$-query chosen-plaintext adversary.

## Formalized Results (`Theorem.lean`)

1. **Single-Round Invertibility (`feistelRound_left_inv`, `feistelRound_right_inv`)**: Every Feistel round `(L, R) ↦ (R, L ⊕ F(R))` is an explicit bijection on `{0,1}^n × {0,1}^n` for arbitrary (not necessarily invertible) round functions `F`.
2. **3-Round Feistel Permutation (`feistel3_bijective`)**: The 3-round Luby–Rackoff Feistel network `Ψ(F₁, F₂, F₃)` is a bijection on `{0,1}^{2n}` with an explicit inverse `feistel3Inv`.
3. **Luby–Rackoff Birthday Collision Bound (`luby_rackoff_collision_bound`)**: In exact cleared-denominator integer arithmetic over a finite probability space of size `Ω`, if each query pair `(i, j)` (`i < j < q`) collides on internal round states `R₁` or `R₂` with probability at most `1 / N` (`N = 2^n`), then the union bound over all `q(q-1)/2` unordered pairs gives `totalBad * N ≤ q * (q - 1) * Ω`, i.e., distinguishing advantage at most $q(q-1) / 2^n$.

## Proof Strategy

- Prove bitwise XOR algebraic cancellation (`bxor_cancel_right`) on `Fin n → Bool` and compose three rounds to establish `feistel3_bijective` constructively.
- Compute the exact double-sum count of ordered pairs `i < j < q` (`2 * count = q * (q - 1)`) via `List.finRange_succ_last` and combine with the per-pair collision bounds to derive `luby_rackoff_collision_bound` constructively (`[propext, Quot.sound]`).
