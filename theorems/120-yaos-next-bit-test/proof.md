# Yao's Next-Bit Test Theorem (1982)

## Historical Context

Andrew C. Yao (1982) proved that a distribution $G$ over $\{0,1\}^n$ is computationally indistinguishable from uniform $U_n$ if and only if no efficient predictor can guess the $i$-th bit of $G$ given its prefix $(G_0, \dots, G_{i-1})$ with non-negligible advantage.

## Proof Walkthrough

1. **Pointwise Next-Bit Predictor Identity (`pointwise_nextBit_identity`)**:
   - Given a distinguisher $D$ and index $i$, Yao's predictor `yaoPredictor D i g u r` feeds $(g_0, \dots, g_{i-1}, r, u_{i+1}, \dots, u_{n-1})$ to $D$ and outputs $r$ if $D = \mathrm{true}$ and $\neg r$ if $D = \mathrm{false}$.
   - Averaging over $r \in \{\mathrm{false}, \mathrm{true}\}$ yields the exact identity relating prediction advantage to the hybrid gap $H_{i+1} - H_i$.

2. **Hybrid Telescoping & Exact Gap (`hybrid_telescope`, `nextBit_advantage_eq_hybrid_gap`)**:
   - Summing over a coordinate-uniform distribution $U$ gives `Adv(P_i) = 4 · (H(i+1) - H(i))`, and telescoping over $i \in \mathrm{Fin}\ n$ recovers $4(\mathbb{E}[D(G)] - \mathbb{E}[D(U)])$.

3. **Averaging to a Single Index (`yao_next_bit_theorem`)**:
   - If $\mathbb{E}[D(G)] - \mathbb{E}[D(U)] \ge \Delta$, averaging over $i \in \mathrm{Fin}\ n$ yields an index $i$ with $n \cdot \mathrm{Adv}(P_i) \ge 4\Delta$ (i.e., $\Pr[P_i = g_i] - 1/2 \ge \Delta / n$).

## Lean 4 Formalization Mapping

- `hybridVec`, `setBit`, `yaoPredictor`, `CoordUniform`, `avgSum`.
- `pointwise_nextBit_identity`, `hybrid_telescope`, `nextBit_advantage_eq_hybrid_gap`, `yao_next_bit_theorem`.
