# Proof of Theorem 143: Misra–Gries Heavy Hitters & Count-Min Sketch

## 1. Theorem Statements

Let $S \in \Sigma^*$ be a finite data stream and $\mathrm{freq}(x, S)$ the exact multiplicity of item $x \in \Sigma$ in $S$.

### Part 1: Misra–Gries Heavy Hitters (1982)
Maintain a summary table of at most $k$ distinct `(key, count)` pairs with positive counts, initialized empty. Upon seeing item $x$:
- If $x$ is in the table, increment its counter.
- Else if the table has fewer than $k$ entries, insert $(x, 1)$.
- Else decrement every counter in the table by $1$ (dropping entries that hit $0$) and increment a ghost counter $\mathrm{decs}$ by $1$.

1. **Core Invariant (`misra_gries_invariant`)**: After processing $S$, the table satisfies `ValidTable k` (size $\le k$, unique keys, positive counts), the conservation law $(k + 1) \cdot \mathrm{decs} + \mathrm{totalCount} = |S|$, and for every $y \in \Sigma$, $\mathrm{freq}(y, S) \le \mathrm{lookup}(y) + \mathrm{decs}$.
2. **Heavy-Hitter Guarantee (`misra_gries_heavy_hitter_found`)**: Every item $y$ with $|S| < (k + 1) \cdot \mathrm{freq}(y, S)$ (i.e., frequency strictly exceeding $|S|/(k+1)$) is guaranteed to appear in the summary with strictly positive estimated count $0 < \mathrm{lookup}(y)$.

### Part 2: Count-Min Sketch (Cormode–Muthukrishnan, 2005)
Given $d$ hash functions $h_1, \dots, h_d : \Sigma \to \mathrm{Fin}\, w$, each row $r$ maintains bucket counts $\mathrm{cmBucket}(h_r, S, b) = |\{a \in S : h_r(a) = b\}|$, and $\mathrm{cmQuery}(x) = \min_{r} \mathrm{cmBucket}(h_r, S, h_r(x))$.

3. **No Underestimation (`cm_never_underestimates`)**: For every $x \in \Sigma$, $\mathrm{freq}(x, S) \le \mathrm{cmQuery}(x)$.
4. **Universal Expected Error (`cm_universal_expected_error`)**: For any 2-universal hash family $H$ of width $w$ (satisfying $w \cdot |\{h \in H : h(a) = h(x)\}| \le |H|$ for all $a \ne x$),
   $$
   w \sum_{h \in H} \bigl(\mathrm{cmRowEst}(h, S, x) - \mathrm{freq}(x, S)\bigr) \le |H| \cdot |S|,
   $$
   equivalently $\mathbb{E}_{h \in H}[\mathrm{cmRowEst}(h, S, x) - \mathrm{freq}(x, S)] \le |S| / w$.

## 2. Proof Architecture

- **Misra–Gries**: We prove `incKey_spec` and `decAll_spec` by structural induction on the entry list, establishing key uniqueness, positivity, exact total-count accounting (each full-table decrement removes $k$ stored counts plus the 1 incoming item, conserving $(k+1)\cdot \mathrm{decs} + \mathrm{totalCount}$), and per-key error monotonicity. Inducting over `List.foldl` yields `misra_gries_invariant`, from which `misra_gries_heavy_hitter_found` follows immediately by contradiction.
- **Count-Min**: `cmRowEst_ge_freq` proves every row overestimates $\mathrm{freq}(x, S)$ by induction on $S$, and folding `min` preserves the lower bound (`cm_never_underestimates`). For `cm_universal_expected_error`, each stream element $a \in S$ contributes $\mathbf{1}[a \ne x \land h(a) = h(x)]$ to the excess of row $h$; summing over $H$ and applying the 2-universality bound at each element of $S$ yields $w \cdot \sum_h \mathrm{excess}(h) \le |H| \cdot |S|$.
