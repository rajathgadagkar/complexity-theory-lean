# Proof of Theorem 146: Cutting Planes Proof System — Chvátal–Gomory Soundness & Poly-Size PHP Refutation

## 1. Theorem Statements

Let `LinIneq n` represent a linear integer inequality $\sum_{i \in \mathrm{Fin}\, n} c_i x_i \ge b$ over Boolean variables $x \in \{0, 1\}^n$. The Cutting Planes (CP) proof system `CPDerives Γ I s` (with step-count $s$) allows:
- Initial axioms $I \in \Gamma$ (`axiom_in`) and Boolean variable bounds $x_i \ge 0$ (`bool_lo`), $-x_i \ge -1$ (`bool_hi`).
- Non-negative integer linear combinations (`add`).
- **Chvátal–Gomory division/rounding (`cg_div`)**: if $d > 0$ divides every coefficient $c_j = d \cdot q_j$, derive $\sum_j q_j x_j \ge \lceil b / d \rceil$, where $\lceil b / d \rceil = \mathrm{ediv}(b + d - 1, d)$.

1. **Soundness (`cp_soundness`)**: Every CP derivation is sound over $\{0, 1\}^n$.
2. **Refutation Soundness (`cp_refutation_implies_unsat`)**: Deriving $0 \ge 1$ (`contradictionIneq n`) implies $\Gamma$ has no satisfying $\{0, 1\}^n$ assignment.
3. **Linear-Size $\mathrm{PHP}^{n+1}_n$ Refutation (`cp_php_poly_refutation`)**: For every $n \ge 1$, the $2n + 1$ linear inequalities encoding $\mathrm{PHP}^{n+1}_n$ (pigeon axioms $\sum_j x_{i,j} \ge 1$ and hole axioms $-\sum_i x_{i,j} \ge -1$) admit a Cutting Planes refutation of size at most $4n + 2$ — exponentially shorter than Haken's $2^{\Omega(n)}$ Resolution lower bound.

## 2. Proof Architecture

- **Chvátal–Gomory Rounding (`ceilDiv_le_of_le_mul`)**: Using Euclidean division $b + d - 1 = d \cdot q + r$ ($0 \le r < d$), $b \le d \cdot k \implies b + d - 1 < d(k + 1) \implies \lceil b / d \rceil \le k$. Inducting on `CPDerives` yields `cp_soundness` and `cp_refutation_implies_unsat`.
- **$\mathrm{PHP}^{n+1}_n$ Refutation (`cp_php_poly_refutation`)**: Summing all $n + 1$ pigeon axioms and $n$ hole axioms via `cp_sum_list` takes at most $2(2n + 1) = 4n + 2$ steps. Every variable $x_{i,j}$ appears once with coefficient $+1$ (in pigeon $i$) and once with coefficient $-1$ (in hole $j$), canceling identically to $0$, while the right-hand sides sum to $(n + 1)(1) + n(-1) = 1$, deriving $0 \ge 1$.
