# The Polynomial Method in Query Complexity

## Historical Context

In 1994, **Noam Nisan and Mario Szegedy** introduced the systematic study of the real multilinear degree $\deg(f)$ of Boolean functions, showing that $\deg(f) \le D(f)$ (deterministic decision-tree depth) and proving polynomial relationships between degree, block sensitivity, and deterministic query complexity. In 1998 (full version 2001), **Robert Beals, Harry Buhrman, Richard Cleve, Michele Mosca, and Ronald de Wolf** extended the polynomial method to **quantum query complexity**, proving that the acceptance probability of any $T$-query quantum algorithm is a multilinear polynomial of degree at most $2T$! Combined with approximation-degree lower bounds (such as Paturi's bound $\widetilde{\deg}(\mathrm{OR}_n) = \Omega(\sqrt{n})$), this immediately proves the optimality of Grover's quantum search algorithm and establishes lower bounds for parity, majority, and collision problems.

## Mathematical Statements

Represent multilinear polynomials over $\mathbb{Z}$ on $\{0, 1\}^n$ by coefficient tables $c : \{0, 1\}^n \to \mathbb{Z}$ (`evalPoly n c x = ∑_I c_I ∏_{i ∈ I} x_i`) with degree bound `HasDegLe n d c`.

1. **Multilinear Product Subadditivity (`polyMul_deg_le`, `evalPoly_polyMul`)**:
   Reducing $x_i^2 = x_i$ via bitwise OR (`vOr I J`), the multilinear product of a degree-$\le d_1$ polynomial and a degree-$\le d_2$ polynomial agrees identically on $\{0, 1\}^n$ and has degree $\le d_1 + d_2$.
2. **Deterministic Decision Trees Have Degree $\le$ Depth (`dtree_to_poly_deg_le`)**:
   Every deterministic decision tree $T$ (`DTree n`) of depth $d$ is represented identically on $\{0, 1\}^n$ by a multilinear polynomial $P_T \in \mathbb{Z}[x_1, \dots, x_n]$ of degree $\le d$, via $P_T(x) = P_{t_0}(x) + x_i (P_{t_1}(x) - P_{t_0}(x))$.
3. **Exact Degree of $\mathrm{OR}_n$ & $D(\mathrm{OR}_n) \ge n$ (`or_deg_eq_n`, `or_det_query_ge_n`)**:
   Using the alternating hypercube sum $\sum_{x \in \{0, 1\}^n} (-1)^{|x|} \prod_{i \in I} x_i = (-1)^n \mathbf{1}[I = 1^n]$, any multilinear polynomial representing $\mathrm{OR}_n$ ($n \ge 1$) has nonzero top coefficient $c_{1^n} \neq 0$, proving $\deg(\mathrm{OR}_n) = n$ and hence $D(\mathrm{OR}_n) \ge n$.
4. **BBCMW Quantum Query Acceptance Probability Degree $\le 2T$ (`quantum_query_deg_le_2T`)**:
   If every accepting basis-state amplitude $\alpha_z(x)$ of a $T$-query quantum algorithm has multilinear degree $\le T$, then its total acceptance probability $\sum_{z \in \mathrm{Acc}} \alpha_z(x)^2$ is represented identically on $\{0, 1\}^n$ by a single multilinear polynomial of degree $\le 2T$.

## Formalization Notes

- Formalized in pure Lean 4 (`v4.36.0`) with zero external dependencies (`Theorem.lean`).
- Uses exact `Int` multilinear polynomials over `allVecs n` with bitwise-OR multilinear reduction.
