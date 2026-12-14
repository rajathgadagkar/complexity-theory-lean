# Proof of Theorem 160: Minsky–Papert Perceptrons Theorem (Parity PTF Degree ≥ n)

## 1. Theorem Statements

1. **XOR Not Linearly Separable (`xor2_not_ltf`)**: No single linear threshold function $w_0 + w_1 x_1 + w_2 x_2$ agrees in sign with $\mathrm{XOR}(x_1, x_2)$ on $\{+1, -1\}^2$.
2. **Orthogonality of Strict Sub-Monomials (`monoChar_ortho_parity`)**: For every strict subset $S \subsetneq [n]$ (`∃ k, S k = false`), the Walsh–Fourier correlation vanishes:
   $$
   \sum_{x \in \{-1, +1\}^n} \chi_S(x) \cdot \chi_{[n]}(x) = 0.
   $$
3. **Minsky–Papert Degree Lower Bound (`parity_ptf_degree_lower_bound`)**: If a polynomial $p(x) = \sum_i c_i \chi_{S_i}(x)$ satisfies $p(x) \cdot \chi_{[n]}(x) > 0$ for all $x \in \{-1, +1\}^n$, then at least one term $S_i$ must contain all $n$ variables (so $\deg(p) \ge n$).

## 2. Proof Architecture

- **Hyperplane Contradiction for XOR**: Summing the four linear threshold inequalities at $(+1, +1), (-1, -1)$ (negative) and $(+1, -1), (-1, +1)$ (positive) yields $0 < 0$.
- **Walsh–Fourier Orthogonality**: Flipping any missing coordinate $k 
otin S$ leaves $\chi_S(x)$ unchanged while negating $\chi_{[n]}(x)$, pairing all $2^n$ terms to cancel identically. Any polynomial $p$ of degree $< n$ therefore has $\sum_x p(x)\chi_{[n]}(x) = 0$, contradicting positivity at every $x \in \{-1, +1\}^n$.
