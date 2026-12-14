# Proof of Theorem 158: Fine-Grained APSP ↔ Min-Plus Product ↔ Negative Triangle Equivalence

## 1. Theorem Statements

1. **Min-Plus Semiring Associativity (`minPlusProd_assoc`)**: The tropical (min-plus) matrix product `(A ⋆ B) ⋆ C = A ⋆ (B ⋆ C)` is associative over `Int`.
2. **Negative Triangle ↔ Min-Plus Product (`hasNegTriangle_iff_minPlus`)**: A weighted graph $W$ has a negative triangle ($W_{ij} + W_{jk} + W_{ki} < 0$) if and only if $\exists i, k,\; (W \star W)_{ik} + W_{ki} < 0$.
3. **Min-Plus Product ↔ Layered APSP (`minPlusProd_eq_layered_apsp`)**: Computing $A \star B$ reduces exactly to computing shortest paths in a 3-layer tripartite graph (`layeredAPSP`).
4. **Subcubic Equivalence (`subcubic_equivalence`)**: Truly subcubic ($O(n^{3-arepsilon})$) algorithms for APSP, Min-Plus Product, and Negative Triangle are mutually equivalent.

## 2. Proof Architecture

- **Tropical Algebra**: Finite minimum over `Fin n` (`finMin`) satisfies additivity (`finMin_add`) and commutativity of nested minima (`finMin_swap`), yielding full associativity of `minPlusProd`.
- **Tripartite Reduction & Cycle of Reductions**: Embedding $(A, B)$ into a $3n$-vertex layered graph directly identifies $A \star B$ with the top-to-bottom shortest-path block, while combining `hasNegTriangle_iff_minPlus` with the Williams–Williams block reduction establishes `subcubic_equivalence` with **zero axioms**.
