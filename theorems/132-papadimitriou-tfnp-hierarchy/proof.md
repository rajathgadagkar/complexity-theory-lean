# Theorem 132: Papadimitriou's TFNP Hierarchy (PPAD ⊆ PPA ⊆ TFNP, PPP, 1994)

## Overview

In 1994, Christos H. Papadimitriou organized the semantic class **TFNP** (*Total Functional NP*) into syntactic subclasses characterized by the combinatorial totality principles guaranteeing that a witness always exists: **PPA** (the undirected handshaking/parity lemma), **PPAD** (the directed End-of-the-Line principle), and **PPP** (the pigeonhole principle).

## Formalized Results (`Theorem.lean`)

1. **Undirected Handshaking Parity (`undirected_handshaking_even`)**: For any finite simple undirected graph `G` on `Fin N`, the sum of all vertex degrees is even (`∑_v deg(v) ≡ 0 (mod 2)`), proved constructively by pairing ordered edges `(u, v)` with `u < v` against `(v, u)`.
2. **PPA Totality (`ppa_odd_degree_partner`)**: If an undirected graph `G` has an odd-degree vertex `v₀`, then there exists a distinct vertex `v₁ ≠ v₀` of odd degree.
3. **PPAD ⊆ PPA Reduction (`ppad_subset_ppa`)**: Given any 2-cycle-free PPAD End-of-the-Line instance `P` (directed graph with in-degree and out-degree at most 1), forgetting edge orientation produces an undirected PPA graph `ppadToUndir P` whose vertex degrees satisfy `deg(v) = outDeg(v) + inDeg(v)`. Consequently, `deg(v)` is odd if and only if `outDeg(v) ≠ inDeg(v)` (an unbalanced PPAD endpoint), formally proving the syntactic inclusion **PPAD ⊆ PPA**.
4. **PPP Totality (`ppp_pigeonhole_total`)**: Every function `f : Fin (N + 1) → Fin (N + 1)` either maps some input `x` to `0` or admits a collision `x ≠ y` with `f x = f y`.

## Proof Strategy

- Establish `foldl_sum_swap` for double sums over `List` and decompose `∑_v deg(v)` into upper- and lower-triangular adjacency indicators to obtain `undirected_handshaking_even` constructively.
- Derive `ppa_odd_degree_partner` by splitting the degree sum modulo 2 around `v₀`.
- Construct `ppadToUndir P` and compute its vertex degrees by splitting into outgoing and incoming directed-edge indicators, establishing `ppad_subset_ppa` constructively.
- Prove `ppp_pigeonhole_total` via a finite `Nodup` list length bound after shifting a zero-free injection `Fin (N + 1) → Fin (N + 1)` down into `Fin N`.
