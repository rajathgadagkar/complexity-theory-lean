# Proof of Theorem 150: Bernstein–Vazirani Algorithm — 1 Quantum Query vs. $n$ Classical Queries

## 1. Theorem Statements

Given black-box access to the inner-product oracle $f_s(x) = \langle s, x \rangle \bmod 2$ for an unknown hidden string $s \in \{0, 1\}^n$:

1. **1-Query Quantum Recovery (`bv_quantum_one_query`)**: Starting from $|0^n\rangle$, applying $H^{\otimes n}$, a single phase-oracle query $O_s |x\rangle = (-1)^{\langle s, x \rangle} |x\rangle$, and $H^{\otimes n}$ produces exact integer-scaled amplitude
   $$
   \mathrm{bvFinalAmplitude}(n, s, y) = \sum_{x \in \{0, 1\}^n} (-1)^{\langle s, x \rangle} (-1)^{\langle x, y \rangle} = \begin{cases} 2^n & \text{if } y = s, \\ 0 & \text{if } y \ne s. \end{cases}
   $$
   Thus measuring in the computational basis recovers $s$ with certainty in **1 quantum query**.
2. **Classical Deterministic Lower Bound (`bv_classical_query_lower_bound`)**: For every deterministic classical query decision tree $T$ of depth $q < n$ querying $f_s(x)$, there exists a hidden string $s \in \{0, 1\}^n$ such that $T.\mathrm{run}(s) \ne s$. Hence $D_Q(\mathrm{BV}_n) \ge n$.

## 2. Proof Architecture

- **Quantum Interference (`bv_quantum_one_query`)**: Proved by induction on $n$ over the Boolean hypercube sum `cubeSum`. Splitting the sum on $x_0 \in \{\mathrm{false}, \mathrm{true}\}$ factors out $(1 + (-1)^{s_0 \oplus y_0})$, which equals $2$ when $s_0 = y_0$ and $0$ when $s_0 \ne y_0$, collapsing the entire $2^n$-term sum constructively to $2^n \cdot \delta_{s, y}$.
- **Classical Decision-Tree Lower Bound (`bv_classical_query_lower_bound`)**: Every binary query tree $T$ of depth $q$ has exactly $2^q$ leaves (`leaves_length`), and every output $T.\mathrm{run}(s)$ lies in `T.leaves` (`run_mem_leaves`). If $T$ correctly identified all $2^n$ strings in `allBits n` (proved duplicate-free of length $2^n$), then `allBits n` would be a subset of `T.leaves`, forcing $2^n \le 2^q$, contradicting $q < n$.
