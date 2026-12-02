# Public Coins: The Goldwasser–Sipser Set Lower-Bound Protocol & GNI ∈ AM

## Historical Context

When **Shafi Goldwasser, Silvio Micali, and Charles Rackoff** (1985) defined interactive proofs (**IP**) with **private coins** and **László Babai** (1985) defined Arthur–Merlin games (**AM**) with **public coins**, it initially seemed that private coins were strictly more powerful—indeed, the Goldreich–Micali–Wigderson protocol for Graph Non-Isomorphism ($\mathrm{GNI}$) relies crucially on keeping the verifier's random bit $b$ secret from the prover.

In 1986, **Shafi Goldwasser and Michael Sipser** stunned the field by proving $\mathbf{IP}[k] \subseteq \mathbf{AM}[k + 2]$: **public coins are just as powerful as private coins**. The engine of their theorem is the **Set Lower-Bound Protocol**, which uses pairwise-independent hashing so that Arthur can verify whether a prover-accessible set $S$ has size at least $K$ versus at most $K/2$ using only public randomness. Applied to the union of the isomorphism orbits of $(G_0, G_1)$—which has size $2P$ when $G_0 \not\cong G_1$ versus $P$ when $G_0 \cong G_1$—the protocol places $\mathrm{GNI} \in \mathbf{AM}$ in just two messages (Arthur sends $(h, y)$, Merlin replies with $x \in S$ satisfying $h(x) = y$). Combined with **Boppana–Håstad–Zachos** (1987), this implies that if $\mathrm{GI}$ were $\mathbf{NP}$-complete then the Polynomial Hierarchy would collapse to $\Sigma_2^p$.

## Mathematical Statements

Let $\mathcal{H}$ be a finite pairwise-independent hash family from $X$ to a codomain $Y$ of size $M > 0$:
- **Uniformity**: for every $x \in X, y \in Y$, $M \cdot |\{h \in \mathcal{H} : h(x) = y\}| = |\mathcal{H}|$.
- **Pairwise Independence**: for every $x_1 \neq x_2 \in X$ and $y \in Y$, $M^2 \cdot |\{h \in \mathcal{H} : h(x_1) = y \land h(x_2) = y\}| = |\mathcal{H}|$.

Define $\mathrm{hitCount}(\mathcal{H}, S, y) = |\{h \in \mathcal{H} : \exists x \in S,\; h(x) = y\}|$.

1. **Soundness — Union Bound (`gs_small_set_soundness`)**: For any finite set $S$ and target $y \in Y$,
   $$M \cdot \mathrm{hitCount}(\mathcal{H}, S, y) \le |S| \cdot |\mathcal{H}|, \quad \text{i.e., } \Pr_{h \in \mathcal{H}}[\exists x \in S,\; h(x) = y] \le \frac{|S|}{M}.$$
2. **Completeness — Bonferroni Inclusion–Exclusion (`gs_large_set_completeness`)**: For any duplicate-free finite set $S$ and target $y \in Y$,
   $$2 M |S| \cdot |\mathcal{H}| \le 2 M^2 \cdot \mathrm{hitCount}(\mathcal{H}, S, y) + |S|(|S| - 1) \cdot |\mathcal{H}|, \quad \text{i.e., } \Pr_{h \in \mathcal{H}}[\exists x \in S,\; h(x) = y] \ge \frac{|S|}{M} - \frac{|S|(|S|-1)}{2 M^2}.$$
3. **Constant Public-Coin AM Gap (`gs_protocol_gap`)**: Setting $M = 2K$ ($K \ge 1$):
   - If $|S| = K$, then $\Pr_h[\exists x \in S,\; h(x) = y] \ge \frac{3}{8}$.
   - If $|S| \le K/2$, then $\Pr_h[\exists x \in S,\; h(x) = y] \le \frac{1}{4}$.
4. **Orbit-Size Dichotomy for $\mathrm{GNI} \in \mathbf{AM}$ (`gni_orbit_dichotomy`)**: Given two duplicate-free orbits $O_0, O_1$ of size $P$, their deduplicated union $O_0 \cup O_1$ has size $2P$ when $O_0 \cap O_1 = \emptyset$ ($G_0 \not\cong G_1$) and size $P$ when $O_0 = O_1$ ($G_0 \cong G_1$), matching the exact factor-of-2 threshold certified by `gs_protocol_gap`.

## Formalization Notes

- Formalized in pure Lean 4 (`v4.36.0`) with zero external dependencies (`Theorem.lean`).
- All probabilistic inequalities are proved in exact cleared-denominator natural-number arithmetic, avoiding floating-point or real-number rounding.
