# Stockmeyer's Approximate Counting Theorem

## Historical Context

In 1983 (SIAM Journal on Computing 1985), **Larry J. Stockmeyer** proved that the cardinality $|S|$ of any $\mathbf{NP}$ witness set $S \subseteq \{0, 1\}^n$ (and more generally any $\sharp\mathbf{P}$ function) can be approximated within a multiplicative factor $(1 \pm \varepsilon)$ in randomized polynomial time with an $\mathbf{NP}$ oracle ($\mathbf{BPP}^{\mathbf{NP}}$). By hashing $S$ into $M$ buckets with a pairwise-independent hash family and testing bucket-load thresholds via an $\mathbf{NP}$ oracle, Chebyshev's inequality concentrates the scaled bucket load $M \cdot Z(h)$ around $|S|$ with constant probability.

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.StockmeyerCounting`), we formalize the complete pairwise-independent hashing and Chebyshev second-moment core in pure integer arithmetic:

1. **Exact First Moment (`stockmeyer_first_moment`)**:
   For any `IsPairwiseOn HF S y` with $M$ buckets and bucket load $Z(h) = |\{x \in S : h(x) = y\}|$:
   $$M \sum_{h \in H} Z(h) = |H| \cdot |S|.$$

2. **Exact Second Moment (`stockmeyer_second_moment`)**:
   $$M^2 \sum_{h \in H} Z(h)^2 = |H| \cdot \bigl(M |S| + |S|(|S| - 1)\bigr).$$

3. **Exact Chebyshev Variance Identity (`stockmeyer_variance_identity`)**:
   $$\sum_{h \in H} (M \cdot Z(h) - |S|)^2 = |H| \cdot |S| \cdot (M - 1).$$

4. **Multiplicative Approximation (`stockmeyer_chebyshev_approx`)**:
   For any precision $k \ge 1$, if $4 k^2 M \le |S|$ (with $|S| \ge 1$), then the bad hashes where $|M \cdot Z(h) - |S|| > |S| / k$ satisfy
   $$4 \cdot |\mathrm{bad}| \le |H|,$$
   and every good hash $h \notin \mathrm{bad}$ satisfies $(k - 1)|S| \le k M \cdot Z(h) \le (k + 1)|S|$.

## Proof Structure

1. **Indicator Decomposition**: Express `bucketLoad HF S y h` as `sumInt S (indH HF y h)` and swap summation order (`sumInt_swap`).
2. **Diagonal vs. Off-Diagonal Split**: In `stockmeyer_second_moment`, separate $x_1 = x_2$ (contributing $M \cdot |H|$) from $x_1 \neq x_2$ (contributing $|H|$ via pairwise independence).
3. **Variance & Chebyshev**: Expand $\sum_h (M Z(h) - |S|)^2$ into the second and first moments to obtain $|H||S|(M - 1)$, then apply Markov's inequality (`sumInt_ge_filter_mul`) to $f(h) = k^2(M Z(h) - |S|)^2$ at threshold $|S|^2$.

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms**.
- Verified with `lean theorems/73-stockmeyer-approximate-counting/Theorem.lean` (exit code 0, zero warnings).
