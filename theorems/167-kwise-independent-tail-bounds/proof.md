# Proof of Theorem 167: k-Wise Independent Moment & Tail Bounds (Pairwise & 4-Wise)

## 1. Theorem Statements

Let $X_0, \dots, X_{n-1} : \Omega 	o \{-1, +1\}$ be zero-mean Rademacher random variables over a finite sample space $\Omega = \mathrm{Fin}\,M$, with sum $S(\omega) = \sum_{i=0}^{n-1} X_i(\omega)$.

1. **General Even-Moment Markov (`even_moment_markov_tail`)**: For any integer threshold $t$ and even exponent $2k$, $|\{\omega : |S(\omega)| \ge |t|\}| \cdot t^{2k} \le \sum_{\omega} S(\omega)^{2k}$.
2. **Pairwise Variance & Chebyshev (`pairwise_variance_additive`, `pairwise_chebyshev_tail`)**: If $\{X_i\}$ are pairwise independent, then $\sum_{\omega} S(\omega)^2 = M \cdot n$ and $|\{\omega : |S(\omega)| \ge |t|\}| \cdot t^2 \le M \cdot n$.
3. **4-Wise Fourth Moment & Quartic Tail (`fourwise_fourth_moment_bound`, `fourwise_quartic_tail`)**: If $\{X_i\}$ are 4-wise independent, then $\sum_{\omega} S(\omega)^4 \le 3 M n^2$ and $|\{\omega : |S(\omega)| \ge |t|\}| \cdot t^4 \le 3 M n^2$.

## 2. Proof Architecture

- **Pairwise Expansion**: Expanding $S(\omega)^2 = \sum_{i,j} X_i(\omega) X_j(\omega)$ cancels all off-diagonal $i 
e j$ sums identically by pairwise independence, leaving $n$ diagonal terms of value $1$ each.
- **4-Wise Quartet Classification**: Expanding $S(\omega)^4 = \sum_{i,j,k,l} X_i X_j X_k X_l$, any index appearing with odd multiplicity causes the expectation over $\Omega$ to vanish by 4-wise independence. Only the $n$ all-equal quartets $(i=j=k=l)$ and the $3n(n-1)$ paired quartets survive, giving the exact identity $M(3n^2 - 2n) \le 3Mn^2$.
