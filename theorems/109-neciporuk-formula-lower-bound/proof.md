# Nečiporuk's Formula Size Lower Bound (1966)

## Historical Context

É. I. Nečiporuk (1966) proved the classical $\Omega(n^2 / \log n)$ lower bound on Boolean formula size over the full binary basis $B_2$ (all 16 binary gates), which remains the strongest known explicit formula lower bound over $B_2$.

## Proof Walkthrough

1. **Unary-Chain Compression (`baseCover`, `baseCover_complete`, `baseCover_length_le`)**:
   - Given a $B_2$-formula $\varphi$ and a variable block $B$ containing $k = \mathrm{blockLeaves}(B, \varphi)$ leaves of $\varphi$, every gate where one child has $0$ leaves in $B$ collapses that child to a constant under any outside restriction $v$, which simply applies a unary function $\psi \in \mathrm{allUnary}$ to the other child without growing `baseCover`.
   - At gates where both children have $\ge 1$ leaf in $B$, combining two base functions with two unary functions multiplies the cover size by $4 \times 4 = 16$, giving $|\mathrm{baseCover}(B, \varphi)| \le 16^{k - 1}$.

2. **Subfunction Counting Bound (`neciporuk_subfunction_bound`)**:
   - Post-composing `baseCover` with the 4 unary functions yields `subfunCover B φ` of size at most $4 \cdot 16^{k - 1} = 4^{2k - 1}$, covering every restriction of $\varphi$ outside $B$.

3. **Disjoint Block Summation (`neciporuk_block_sum_le_leafSize`)**:
   - Summing `blockLeaves` over any family of pairwise-disjoint blocks $B_1, \dots, B_m$ bounds `φ.leafSize` from below by $\sum_{j=1}^m \mathrm{blockLeaves}(B_j, \varphi)$.

## Lean 4 Formalization Mapping

- `B2Formula`, `B2Formula.leafSize`, `B2Formula.blockLeaves`, `allUnary`, `baseCover`, `subfunCover`.
- `baseCover_complete`, `baseCover_length_le`, `neciporuk_subfunction_bound`, `neciporuk_block_sum_le_leafSize`.
