# Proof Walkthrough & History — Theorem 24: Mahaney's Theorem (Sparse $\mathbf{NP}$-Hard Sets Imply $\mathbf{P} = \mathbf{NP}$)

## Historical Context

In 1977, Berman and Hartmanis conjectured that all $\mathbf{NP}$-complete sets are polynomial-time isomorphic—and in particular, no sparse set can be $\mathbf{NP}$-complete unless $\mathbf{P} = \mathbf{NP}$. In 1982, Stephen R. Mahaney proved this landmark theorem: **if there exists a sparse $\mathbf{NP}$-hard set under polynomial-time many-one reductions ($\le_m^p$), then $\mathbf{P} = \mathbf{NP}$**.

Later, Ogiwara and Watanabe (1991) and Arora–Barak streamlined the proof into an elegant deterministic interval-pruning algorithm over the monotone $\mathbf{NP}$ language $\mathrm{LEFT\text{-}SAT} = \{\langle \varphi, a \rangle : \exists b \ge a,\; \varphi(b) = 1\}$.

## Proof Architecture

1. **Maximal Witness & Antitonicity (`exists_max_witness`, `hasWitnessFrom_iff_le_max`):**
   - Every satisfiable predicate $P : \mathbb{N} \to \mathrm{Bool}$ on $[0, N)$ has a unique largest witness $w_{\max} < N$, and $\mathrm{HasWitnessFrom}\,P\,a\,N \iff a \le w_{\max}$.
2. **Collision-or-Sparsity Pruning (`findCollision`, `pruneOne`, `pruneOne_spec`):**
   - Given a sorted disjoint list `Is` of $> K$ half-open intervals `[lo, hi)` and a many-one reduction $g$ mapping `HasWitnessFrom P · N` into a sparse set $S_{\mathrm{fin}}$ of size $\le K$:
     - **Case A (Collision):** If two left endpoints among the first $K + 1$ intervals satisfy $g(I_i.\mathrm{lo}) = g(I_j.\mathrm{lo})$ ($i < j$), then $I_i$ cannot contain $w_{\max}$ (otherwise $g(I_i.\mathrm{lo}) \in S_{\mathrm{fin}}$ while $g(I_j.\mathrm{lo}) \notin S_{\mathrm{fin}}$), so erasing $I_i$ preserves $w_{\max}$.
     - **Case B (All Distinct):** If all $K + 1$ left endpoints have pairwise distinct $g$-images, then by $|S_{\mathrm{fin}}| \le K$ and antitonicity, $I_K.\mathrm{lo}$ cannot have any witness $\ge I_K.\mathrm{lo}$, so $w_{\max} < I_K.\mathrm{lo}$ and truncating to `Is.take K` preserves $w_{\max}$.
   - Crucially, `pruneToK` makes **zero queries** to $S$!
3. **Iterative Halving Search (`mahaneySearch`, `mahaney_search_correct`, `mahaneys_theorem`):**
   - Starting from $[0, 2^n)$, $n$ rounds of `pruneToK ∘ splitAll` produce at most $K$ singleton intervals containing $w_{\max}$ whenever $P$ is satisfiable, deciding satisfiability deterministically in $O(n K^2)$ time and yielding $\mathbf{P} = \mathbf{NP}$.

## Lean 4 Mapping

| Mathematical Result | Lean 4 Declaration |
|---|---|
| Existence of maximal witness $w_{\max}$ | `exists_max_witness` |
| Soundness of collision-or-sparsity pruning | `pruneOne_spec` |
| Exact correctness of `mahaneySearch` | `mahaney_search_correct` |
| Mahaney's Theorem (sparse $\mathbf{NP}$-hard $\implies \mathbf{P} = \mathbf{NP}$) | `mahaneys_theorem` |
