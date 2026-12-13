# Proof of Theorem 149: CHSH Bell Inequality & Tsirelson's $2\sqrt{2}$ Quantum Bound

## 1. Theorem Statements

### Part 1: Classical CHSH Bell Inequality (Clauser–Horne–Shimony–Holt, 1969)
1. **Deterministic Bound (`chsh_deterministic_bound`)**: For all $a_0, a_1, b_0, b_1 \in \{-1, +1\}$,
   $$
   -2 \le a_0 b_0 + a_0 b_1 + a_1 b_0 - a_1 b_1 \le 2.
   $$
2. **Local Hidden Variable Bound (`chsh_lhv_bound`)**: For any finite distribution with non-negative weights $w : \mathrm{Fin}\, m \to \mathbb{Z}$ summing to $W = \sum_i w_i$, the weighted CHSH correlation $S = \sum_i w_i \cdot \mathrm{chshVal}(a_0(i), a_1(i), b_0(i), b_1(i))$ satisfies $-2W \le S \le 2W$.

### Part 2: Tsirelson's $2\sqrt{2}$ Quantum Bound (Tsirelson, 1980)
3. **Tsirelson Upper Bound (`tsirelson_quantum_bound`)**: For any quantum vector representation $u_0, u_1, v_0, v_1 \in \mathbb{Z}^d$ with $\|u_0\|^2 = \|u_1\|^2 = N_A$ and $\|v_0\|^2 = \|v_1\|^2 = N_B$, the CHSH quantum correlation $S = \langle u_0, v_0 \rangle + \langle u_0, v_1 \rangle + \langle u_1, v_0 \rangle - \langle u_1, v_1 \rangle$ satisfies
   $$
   S^2 \le 8 N_A N_B \qquad\Bigl(\text{equivalently } \frac{|S|}{\sqrt{N_A N_B}} \le 2\sqrt{2}\Bigr).
   $$
4. **Tight Quantum Violation Witness (`tsirelson_tight_witness`)**: In $\mathbb{Z}^2$, $u_0 = (1, 0)$, $u_1 = (0, 1)$, $v_0 = (1, 1)$, $v_1 = (1, -1)$ satisfy $N_A = 1$, $N_B = 2$, and achieve $S = 4$, attaining exact equality $S^2 = 16 = 8 N_A N_B$ while strictly exceeding the classical bound $4 N_A N_B = 8$.

## 2. Proof Architecture

- **Classical Bound**: Exhaustive 16-case verification (`decide`) establishes `chsh_deterministic_bound` with zero axioms; folding non-negative weights extends it to `chsh_lhv_bound`.
- **Tsirelson's Bound**: Rewrite $S = a + b$ where $a = \langle u_0, v_0 + v_1 \rangle$ and $b = \langle u_1, v_0 - v_1 \rangle$. Using $(a + b)^2 \le 2a^2 + 2b^2$ (since $(a - b)^2 \ge 0$), applying Cauchy–Schwarz (`cauchy_schwarz`) to both terms, and invoking the exact parallelogram law (`parallelogram_law`) $\|v_0 + v_1\|^2 + \|v_0 - v_1\|^2 = 2\|v_0\|^2 + 2\|v_1\|^2 = 4 N_B$ yields
  $$
  S^2 \le 2 N_A \bigl(\|v_0 + v_1\|^2 + \|v_0 - v_1\|^2\bigr) = 2 N_A (4 N_B) = 8 N_A N_B.
  $$
