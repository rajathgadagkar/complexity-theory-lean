# Proof Walkthrough & History — Theorem 18: The Valiant–Vazirani Isolation Lemma

## Historical Context

In 1986, Leslie Valiant and Vijay Vazirani proved a landmark theorem connecting decision and counting complexity: **$\mathbf{NP}$ is as easy as detecting unique solutions** ($\mathrm{SAT} \le_{rp} \mathrm{USAT}$). Specifically, given a Boolean formula $\varphi(x_1, \dots, x_n)$ with an arbitrary nonempty set $S \subseteq \{0, 1\}^n$ of satisfying assignments, intersecting $S$ with the kernel of a random affine linear map $H_{A, b}(x) = A x \oplus b : \mathbb{F}_2^n \to \mathbb{F}_2^k$ (for a randomly chosen $k \in \{0, \dots, n+1\}$) isolates a **unique** satisfying assignment with probability $\Omega(1/n)$ (and probability $\ge 1/8$ once $k$ matches $\lfloor \log_2 |S| \rfloor + 2$).

This isolation lemma is a key ingredient in Toda's Theorem ($\mathbf{PH} \subseteq \mathbf{P}^{\sharp\mathbf{P}}$), where unique-solution detection feeds into parity-based collapse ($\mathbf{\oplus P}$).

## Proof Architecture

1. **$\mathbb{F}_2$ Inner Product & Balancing (`dot_xor_right`, `dot_flip_left`, `dot_zero_count`):**
   - For any nonzero $v \in \mathbb{F}_2^n$ (with $v_i = 1$), flipping coordinate $i$ of $a$ negates $\langle a, v \rangle$.
   - This involution pairs up $\{a : \langle a, v \rangle = 0\}$ and $\{a : \langle a, v \rangle = 1\}$, proving $|\{a \in \mathbb{F}_2^n : \langle a, v \rangle = 0\}| = 2^{n-1}$.
2. **Exact Pairwise Independence of Affine Hashing (`row_zero_count`, `row_pair_zero_count`, `hash_zero_count`, `hash_pair_zero_count`):**
   - Each affine row $(a, b) \in \mathbb{F}_2^n \times \mathbb{F}_2$ hashes $x$ to $0$ iff $\langle a, x \rangle = b$.
   - Out of $2^{n+1}$ rows, exactly $2^n$ map $x \mapsto 0$, and for $x \neq y$, exactly $2^{n-1}$ map both $x, y \mapsto 0$ (since $\langle a, x \rangle = b = \langle a, y \rangle \iff \langle a, x \oplus y \rangle = 0$ and $b = \langle a, x \rangle$).
   - By product counting over $k$ independent rows (`count_allHashes_pred`), out of $(2^{n+1})^k$ affine maps $H : \mathbb{F}_2^n \to \mathbb{F}_2^k$:
     - $|\{H : H(x) = 0^k\}| = (2^n)^k$,
     - $|\{H : H(x) = 0^k \land H(y) = 0^k\}| = (2^{n-1})^k$ for $x \neq y$.
3. **Bonferroni / Disjoint-Isolation Bound (`uniqueHit_lower_bound`, `sum_uniqueHit_le_isolates`, `isolates_count_lower_bound`):**
   - For each $x \in S$, the event `uniqueHit H x S` ($H(x) = 0^k$ and $H(y) \neq 0^k$ for all $y \in S \setminus \{x\}$) has count at least $(2^n)^k - (|S| - 1)(2^{n-1})^k$.
   - Because the events `uniqueHit · x S` are pairwise disjoint across $x \in S$ and each implies `isolates H S`, summing over $S$ gives:
     $$|\{H : |S \cap H^{-1}(0^k)| = 1\}| + |S|(|S| - 1)(2^{n-1})^k \ge |S|(2^n)^k.$$
4. **Isolation Probability $\ge 1/8$ (`valiant_vazirani_isolation`):**
   - If $|S| = 1$, $k = 0$ isolates $S$ with probability $1 \ge 1/8$.
   - If $2 \le |S| \le 2^n$, choosing $k \in [2, n + 1]$ with $2^{k-2} \le |S| \le 2^{k-1}$ gives $8 \cdot |\{H : \mathrm{isolates}\,H\,S\}| \ge 4^k (2^{n-1})^k = (2^{n+1})^k = |\mathrm{AllHashes}|$.

## Lean 4 Mapping

| Mathematical Result | Lean 4 Declaration |
|---|---|
| $\mathbb{F}_2$ orthogonality count $2^{n-1}$ | `dot_zero_count` |
| Single-row uniformity & pairwise independence | `row_zero_count`, `row_pair_zero_count` |
| Multi-row uniformity & pairwise independence | `hash_zero_count`, `hash_pair_zero_count` |
| Bonferroni isolation count lower bound | `isolates_count_lower_bound` |
| Valiant–Vazirani Isolation Lemma ($\ge 1/8$) | `valiant_vazirani_isolation` |
