# Proof Walkthrough & History — Theorem 26: Randomized Communication Complexity (Equality & Newman's Theorem)

## Historical Context

- **Public-Coin Equality ($\mathrm{EQ}_n$):** Whereas deterministic communication complexity requires $D(\mathrm{EQ}_n) \ge n$ bits, Yao (1979) showed that randomness yields an exponential savings: with shared **public coins** $r \in \mathbb{F}_2^n$, Alice sends the single bit $\langle r, x \rangle$ and Bob compares it with $\langle r, y \rangle$, achieving $O(1)$ communication with one-sided error $1/2$ (or $2^{-k}$ with $k$ bits).
- **Newman's Theorem (1991):** Ilan Newman proved that public coins save at most $O(\log n)$ bits over **private coins**: any public-coin randomized protocol on $\{0, 1\}^n \times \{0, 1\}^n$ (with an arbitrarily large shared random string space $\Omega$) can be simulated by a private-coin protocol that samples uniformly from a fixed multiset $T$ of $O(n)$ public strings, adding only $O(\log n)$ communication bits!

## Proof Architecture

1. **Public-Coin Equality Protocol (`eq_pub_completeness`, `eq_pub_soundness`, `eq_pub_amplified`):**
   - `eqPubProto r x y := (dot r x == dot r y)` has 0 error when $x = y$ and exact error $2^{n-1} / 2^n = 1/2$ when $x \neq y$.
   - Repeating $k$ times (`eqPubAmplified`) yields exact error $2^{-k}$ using $k$ bits.
2. **Exact Pure-`Nat` Exponential Chernoff Bound (`sum_weight_allTuples`, `chernoff_one_twelfth`):**
   - Avoids real analysis and `exp` entirely by assigning integer weight $4^{(\# \text{errors in } T)}$ to each $t$-tuple $T \in \Omega^t$.
   - Proves the exact MGF identity $\sum_{T \in \Omega^t} 4^{\# \text{errors}(T)} = (|\Omega| + 3|\mathrm{Bad}|)^t$.
   - For $12 |\mathrm{Bad}| \le |\Omega|$ (error $\le 1/12$) and $t = 3m$, threshold $m$ (error rate $\ge 1/3$):
     $$4^{3m} \cdot 4^m \cdot |\mathrm{BadTuples}| = 256^m \cdot |\mathrm{BadTuples}| \le 5^{3m} |\Omega|^{3m} = 125^m |\Omega|^{3m}.$$
     Since $2 \cdot 125 = 250 < 256$, we get $2^m \cdot |\mathrm{BadTuples}| < |\Omega|^{3m}$ for every $m \ge 1$!
3. **Newman's Theorem (`newmans_theorem`, `newmans_theorem_nbit`):**
   - Union-bounding `chernoff_one_twelfth` over all $|X \times Y| \le 2^m$ inputs proves the existence of a single fixed list $T$ of $3m$ strings from $\Omega$ with error strictly $< 1/3$ on every input.
   - For $n$-bit inputs $\{0, 1\}^n \times \{0, 1\}^n$ ($|X \times Y| = 2^{2n} \le 2^{2n+1}$), taking $m = 2n + 1$ yields a fixed table $T$ of $6n + 3$ strings, requiring only $\lceil \log_2(6n + 3) \rceil = O(\log n)$ private random bits!

## Lean 4 Mapping

| Mathematical Result | Lean 4 Declaration |
|---|---|
| 1-bit public-coin $\mathrm{EQ}_n$ completeness & soundness ($1/2$) | `eq_pub_completeness`, `eq_pub_soundness` |
| $k$-bit amplified public-coin $\mathrm{EQ}_n$ error ($2^{-k}$) | `eq_pub_amplified` |
| Integer MGF identity $\sum_T 4^{\#\text{err}(T)} = (|\Omega| + 3|\mathrm{Bad}|)^t$ | `sum_weight_allTuples` |
| Pure-`Nat` exponential Chernoff bound ($2^m \cdot |\mathrm{BadTuples}| < |\Omega|^{3m}$) | `chernoff_one_twelfth` |
| Newman's Theorem (general & $n$-bit inputs, $t = 6n + 3$) | `newmans_theorem`, `newmans_theorem_nbit` |
