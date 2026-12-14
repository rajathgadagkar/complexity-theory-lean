# Proof of Theorem 164: Plotkin Bound & Walsh–Hadamard Code Tightness

## 1. Theorem Statements

1. **Plotkin Double-Counting Inequality (`plotkin_double_count`)**: For any binary code $C : \mathrm{Fin}\,M 	o \{0, 1\}^n$ of minimum pairwise Hamming distance $d$,
   $$
   2 M(M - 1) d \le M^2 n.
   $$
2. **Plotkin Bound (`plotkin_bound`)**: For $M \ge 1$ and $2d \ge n$, $M(2d - n) \le 2d$.
3. **Walsh–Hadamard Tightness (`hadamard_code_exact_distance`)**: For every $k \ge 1$ and distinct messages $u 
e v \in \{0, 1\}^k$, the Walsh–Hadamard codewords $x \mapsto \langle u, x angle mod 2$ and $x \mapsto \langle v, x angle mod 2$ have exact Hamming distance $2^{k-1} = n / 2$.

## 2. Proof Architecture

- **Column Double Counting**: For each coordinate column with $z$ zeros and $o$ ones ($z + o = M$), the number of disagreeing ordered pairs is $2zo$, and $4zo \le (z+o)^2 = M^2$ (`col_diff_bound`). Summing over all $n$ columns gives $2 M(M-1) d \le M^2 n$, and cancelling $M \ge 1$ yields $M(2d - n) \le 2d$.
- **Hadamard Distance**: Splitting $\{0, 1\}^{k+1}$ along the first coordinate either pairs complementary functions (summing to $2^k$ by `cubeCount_add_not`) when $u_0 
e v_0$, or doubles the inductive distance $2 \cdot 2^{k-1} = 2^k$ when $u_0 = v_0$.
