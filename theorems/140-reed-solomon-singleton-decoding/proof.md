# Theorem 140: Reed–Solomon Codes, Singleton Bound & Unique Decoding (1960 / 1964)

## Overview

In 1960, Irving S. Reed and Gustave Solomon introduced polynomial-evaluation error-correcting codes over finite fields. In 1964, Richard C. Singleton proved that every $q$-ary block code of length $n$ and minimum Hamming distance $d$ has size at most $q^{n - d + 1}$. Reed–Solomon codes achieve this bound with equality (*Maximum Distance Separable*, MDS) and uniquely decode up to $\lfloor (d - 1)/2 \rfloor$ symbol errors.

## Formalized Results (`Theorem.lean`)

1. **Hamming Triangle Inequality & Unique Decoding Radius (`hammingDist_triangle`, `unique_decoding_radius`)**: Proves constructively that Hamming distance obeys the triangle inequality, and consequently no received word `r` can lie within Hamming distance `t` of two distinct codewords whenever `2 * t < d`.
2. **The Singleton Bound (`singleton_bound`)**: For any `q`-ary block code `C` (`C.Nodup`) of blocklength `n` and minimum Hamming distance `d` (`1 ≤ d ≤ n`), `C.length ≤ q ^ (n - d + 1)`.
3. **Reed–Solomon MDS Minimum Distance (`reed_solomon_mds`)**: Over any field `F` and any `n` distinct evaluation points `α : Fin n → R`, any two message polynomials `p, q` of length `≤ k` (`k ≤ n`) that are not identically equal on `R` encode to codewords with Hamming distance at least `n - k + 1`, achieving the Singleton bound with equality.

## Proof Strategy

- Prove `hammingDist_triangle` by induction over `List.finRange n` and derive `unique_decoding_radius` constructively.
- Prove `singleton_bound` by puncturing `C` to the first `m = n - d + 1` coordinates: the projection is injective on `C` (otherwise two distinct codewords would differ in at most `d - 1` coordinates), embedding `C` injectively into the `q^m`-element list `allWords m q`.
- Prove `reed_solomon_mds` by partitioning the `n` evaluation positions into agreement and disagreement sets and applying Ruffini's root-count bound (`poly_zero_of_roots`) to `polySub F p q` to show strictly fewer than `k` agreements.
