# Proof of Theorem 157: Information-Theoretic Comparison Sorting Lower Bound & Adversary Bound

## 1. Theorem Statements

1. **Decision-Tree Lower Bound (`comparison_sorting_lower_bound`)**: Every comparison decision tree `T` that correctly sorts all $n!$ permutations of `Fin n` has depth $d$ satisfying $n! \le 2^d$.
2. **Stirling-Type Exponential Lower Bound (`half_pow_le_factorial`)**: For all $n \in \mathbb{N}$, $(n / 2)^{n / 2} \le n!$, yielding $d = \Omega(n \log n)$.
3. **Adversary Maximum-Finding Bound (`max_finding_adversary_lower_bound`)**: Any comparison algorithm finding the maximum of $n \ge 1$ elements performs at least $n - 1$ comparisons in the worst case.

## 2. Proof Architecture

- **Leaf Counting & Permutation Counting**: By structural induction on `CompTree`, a tree of depth $d$ has at most $2^d$ leaves (`leaves_le_two_pow_depth`). Since a correct sorting tree must map distinct permutations of `Fin n` to distinct leaves, counting all $n!$ permutations yields $n! \le \mathrm{leaves}(T) \le 2^d$.
- **Adversary Argument**: Maintaining the set of elements that have never lost a comparison, each comparison eliminates at most one undefeated element; if fewer than $n - 1$ comparisons occur, at least two elements remain undefeated, allowing an adversary to make the unchosen element strictly larger.
