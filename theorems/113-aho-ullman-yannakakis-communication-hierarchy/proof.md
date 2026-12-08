# Aho–Ullman–Yannakakis Theorem ($\mathbf{P}^{cc} = \mathbf{NP}^{cc} \cap \mathbf{coNP}^{cc}$, 1983)

## Historical Context

Alfred Aho, Jeffrey Ullman, and Mihalis Yannakakis (1983) proved that in two-party communication complexity, simultaneous nondeterministic and co-nondeterministic rectangle covers of sizes $k_1$ and $k_0$ yield a deterministic protocol of cost $O(\log k_1 \cdot \log k_0)$, establishing $\mathbf{P}^{cc} = \mathbf{NP}^{cc} \cap \mathbf{coNP}^{cc}$.

## Proof Walkthrough

1. **Row/Column Disjointness (`disjoint_row_or_col`)**:
   - Any two disjoint rectangles $R, S$ over $X \times Y$ are either row-disjoint ($R_A \cap S_A = \emptyset$) or column-disjoint ($R_B \cap S_B = \emptyset$).

2. **Bipartite Halving / Double-Counting Lemma (`auy_double_counting_halving`)**:
   - For any nonempty lists `ones` and `zeros` where every pair $(R, S)$ is row-disjoint or column-disjoint, double-counting pairs yields
     $$|\mathrm{ones}| \cdot |\mathrm{zeros}| \le \sum_{R \in \mathrm{ones}} \deg_{\mathrm{row}}(R) + \sum_{S \in \mathrm{zeros}} \deg_{\mathrm{col}}(S).$$
   - Hence either some $R \in \mathrm{ones}$ is row-disjoint from at least $|\mathrm{zeros}|/2$ rectangles in `zeros`, or some $S \in \mathrm{zeros}$ is column-disjoint from at least $|\mathrm{ones}|/2$ rectangles in `ones`, driving the $O(\log k_1 \cdot \log k_0)$ halving protocol.

3. **Cover Disjointness & Exact Evaluation (`auy_cover_disjoint_and_exact`)**:
   - Every pair from a 1-cover and a 0-cover of $f$ is row- or column-disjoint, and `auyEval` decides $f$ exactly.

## Lean 4 Formalization Mapping

- `Rect`, `RectDisjoint`, `RowDisjoint`, `ColDisjoint`, `disjoint_row_or_col`.
- `auy_double_counting_halving`, `auyEval`, `auy_cover_disjoint_and_exact`.
