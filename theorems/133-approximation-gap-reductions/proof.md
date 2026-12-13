# Theorem 133: Approximation Algorithms & Gap-Preserving Reductions

## Overview

Approximation complexity pairs polynomial-time approximation algorithms with hardness-of-approximation reductions. This formalization captures three foundational results: the classic 2-approximation for Minimum Vertex Cover via maximal matchings, the 1/2-approximation for unweighted Max-Cut via local optimality, and the general gap-preserving reduction framework that converts approximation algorithms beating a threshold into deciders for promise gap problems.

## Formalized Results (`Theorem.lean`)

1. **Vertex Cover 2-Approximation (`vertex_cover_two_approx`)**: For any maximal matching `M` of an edge list `E`, the set `matchingVertices M` of all endpoints of `M` is a valid vertex cover of `E`, and its size `2 * |M|` satisfies `|matchingVertices M| ≤ 2 * |C*|` for every optimal vertex cover `C*`.
2. **Max-Cut 1/2-Approximation (`max_cut_half_approx`)**: For any loopless graph `E` on `Fin n` and any locally optimal cut `cut` (where every vertex has at least as many incident cut edges as uncut edges), `|E| ≤ 2 * cutSize E cut`, guaranteeing a cut of size at least `|E|/2 ≥ OPT/2`.
3. **Gap-Preserving Reduction Hardness (`gap_reduction_decides_promise`)**: Given a gap-preserving reduction `R` from a promise problem `(Yes, No)` to a maximization problem `opt` with completeness `c` and soundness `s`, any `num/den`-approximation algorithm `alg` satisfying `den * s < num * c` yields a Boolean decider separating `Yes` from `No`.

## Proof Strategy

- Prove `matching_le_cover_of_matching` by induction on `IsMatching E M`, removing one covered endpoint from `C` per matching edge to establish `|M| ≤ |C*|`, then double both sides via `matchingVertices_length`.
- Prove `max_cut_half_approx` by double-counting incident cut and uncut edges over all vertices (`∑_v incidentCut v = 2 * cutSize`, `∑_v incidentUncut v = 2 * (|E| - cutSize)`) and summing the local-optimality inequalities.
- Prove `gap_reduction_decides_promise` by thresholding `num * c ≤ den * alg (R.reduce x)` and comparing the completeness and soundness inequalities.
