# Proof of Theorem 152: Ackermann Function & Primitive Recursive Separation

## 1. Theorem Statements

Let `ack : Nat → Nat → Nat` denote the Ackermann–Péter function and `PR k` the inductive class of $k$-ary primitive recursive functions (zero, successor, projections, composition, and primitive recursion):

1. **Strict Monotonicity (`ack_strict_mono_right`, `ack_mono_left`)**: `ack` is strictly increasing in both arguments.
2. **Ackermann Domination (`primRec_dominated`)**: For every $f \in \mathrm{PR}_k$, there exists a constant rank $c \in \mathbb{N}$ such that for every input vector $x \in \mathbb{N}^k$,
   $$
   f(x_0, \dots, x_{k-1}) < \mathrm{ack}\!\left(c,\, \sum_{i=0}^{k-1} x_iight).
   $$
3. **Separation Theorem (`ack_diag_not_primRec`)**: For every $f \in \mathrm{PR}_1$, there exists $n \in \mathbb{N}$ such that $f(n) 
e \mathrm{ack}(n, n)$.

## 2. Proof Architecture

- **Ackermann Hierarchy**: We prove `ack_gt_right` ($n < \mathrm{ack}(m, n)$), `ack_le_succ_left_pred` ($\mathrm{ack}(m, n+1) \le \mathrm{ack}(m+1, n)$), `ack_comp_self` ($\mathrm{ack}(m, \mathrm{ack}(m, n)) \le \mathrm{ack}(m+2, n)$), and the linear scaling bound `mul_le_ack` ($m \cdot a \le \mathrm{ack}(2m+2, a)$).
- **Structural Induction on `PR k`**: Base cases (`zero`, `succ`, `proj`) use ranks $0$ and $1$. Composition combines a uniform rank `uniform_rank` for inner functions with `sumVec_le_mul_bound` and `mul_le_ack`. Primitive recursion uses `primRecLoop` and induction on the recursion counter $y$ to bound each iteration by $\mathrm{ack}(c+1, y + \sum \mathrm{tail})$.
- **Diagonalization**: Evaluating `primRec_dominated` at $x = (c)$ yields $f(c) < \mathrm{ack}(c, c)$, hence $f(c) 
e \mathrm{ack}(c, c)$.
