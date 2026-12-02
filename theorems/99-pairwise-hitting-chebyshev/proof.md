# Pairwise-Independent Hitting Sets, Chebyshev's Inequality & $\mathbf{RP}$ Amplification

## Historical Context

Standard error reduction for $\mathbf{RP}$ from $1/2$ to $1/(2k)$ using $k$ independent trials requires $k \cdot m$ random bits. Chor and Goldreich (1989) and Cohen and Wigderson (1989) showed that **pairwise-independent** hash families $h : [k] \to [M]$ achieve error at most $1/k$ (and $\le 1/(2t)$ with $k = 2t$) using only $O(\log M)$ random bits via **Chebyshev's inequality**.

## Proof Walkthrough

1. **Exact First Moment (`pairwise_first_moment`)**:
   - By uniformity of each coordinate $h(i)$ over $\mathrm{Fin}\ M$, swapping sums yields
     $$M \cdot \sum_{h \in H} X_A(h) = |H| \cdot k \cdot |A|.$$

2. **Exact Second Moment (`pairwise_second_moment`)**:
   - Expanding $X_A(h)^2 = \sum_{i,j} \mathbf{1}_{A}(h(i)) \mathbf{1}_A(h(j))$ and splitting into diagonal ($i = j$, using uniformity) and off-diagonal ($i \neq j$, using pairwise independence) terms gives
     $$M^2 \sum_{h \in H} X_A(h)^2 = |H| \cdot k \cdot |A| \cdot M + |H| \cdot k(k - 1) \cdot |A|^2.$$

3. **Chebyshev Variance Identity (`pairwise_chebyshev_bound`)**:
   - Combining the first and second moments gives the exact cleared-denominator variance identity:
     $$\sum_{h \in H} \bigl(M \cdot X_A(h) - k \cdot |A|\bigr)^2 = |H| \cdot k \cdot |A| \cdot (M - |A|).$$

4. **$\mathbf{RP}$ Hitting-Set Amplification (`rp_pairwise_amplification`)**:
   - Every $h \in H$ with $X_A(h) = 0$ contributes $(k \cdot |A|)^2$ to the left-hand side. When $|A| \ge M / 2$, $M - |A| \le |A|$, and canceling $k \cdot |A|^2 > 0$ yields $\mathrm{missCount} \cdot k \le |H|$.

## Lean 4 Formalization Mapping

- `PairwiseFamily`, `hitCount`: Pairwise-independent $k$-point sampler family over $\mathrm{Fin}\ M$.
- `pairwise_first_moment`, `pairwise_second_moment`: Exact first and second moments.
- `pairwise_chebyshev_bound`: Exact integer Chebyshev variance identity.
- `rp_pairwise_amplification`: Error bound $\Pr[X_A = 0] \le 1/k$ for $|A| \ge M/2$.
