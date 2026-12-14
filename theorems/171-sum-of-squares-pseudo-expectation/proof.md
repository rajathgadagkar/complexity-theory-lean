# Proof of Theorem 171: Sum-of-Squares (Positivstellensatz) Soundness & Pseudo-Expectation Duality Barrier

## 1. Theorem Statements

A degree-$d$ Sum-of-Squares (SoS) refutation of $\{f_j(x) = 0\}$ over $\{-1, +1\}^n$ consists of polynomials $\{s_k\}$ with $\deg(s_k) \le d/2$ and ideal multipliers $\{p_j\}$ with $\deg(p_j f_j) \le d$ such that $\sum_k s_k(x)^2 + \sum_j p_j(x) f_j(x) = -1$ on $\{-1, +1\}^n$.

1. **SoS Soundness (`sos_soundness`)**: Every SoS refutation certifies that $\{f_j(x) = 0\}$ has no solution in $\{-1, +1\}^n$.
2. **Pseudo-Expectation Duality Barrier (`sos_pseudo_expectation_barrier`)**: If a degree-$d$ pseudo-expectation $	ilde{\mathbb{E}}$ satisfies $	ilde{\mathbb{E}}[1] > 0$, $	ilde{\mathbb{E}}[s^2] \ge 0$ for all $\deg(s) \le d/2$, and $	ilde{\mathbb{E}}[p_j f_j] = 0$ for all $\deg(p_j f_j) \le d$, then no degree-$d$ SoS refutation exists.
3. **Parity SoS Degree Lower Bound (`parity_sos_degree_lower_bound`)**: For the parity contradiction on $\{-1, +1\}^n$, the uniform cube expectation $	ilde{\mathbb{E}}[p] = \sum_{x \in \{-1,+1\}^n} p(x)$ is a valid pseudo-expectation up to degree $n - 1$, ruling out all SoS refutations of degree $< n$.

## 2. Proof Architecture

- **Positivity of Squares**: Every square $s(x)^2 \ge 0$ over $\mathbb{Z}$, so at any common root $x$ we obtain $0 \le \sum_k s_k(x)^2 = -1$, contradiction.
- **Duality Barrier**: Applying $	ilde{\mathbb{E}}$ to $\sum_k s_k^2 + \sum_j p_j f_j = -1$ yields $0 \le 	ilde{\mathbb{E}}[\sum_k s_k^2] = -	ilde{\mathbb{E}}[1] < 0$, contradiction. Instantiating $	ilde{\mathbb{E}}$ with the uniform hypercube sum immediately proves `parity_sos_degree_lower_bound`.
