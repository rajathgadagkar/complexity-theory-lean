# Proof of Theorem 165: Johnson–Lindenstrauss Rademacher Moment Core & Concentration

## 1. Theorem Statements

For $x \in \mathbb{Z}^d$ and $r \in \{-1, +1\}^d$, let $Y(r, x) = \sum_{i=0}^{d-1} r_i x_i$.

1. **Exact Second Moment (`rademacher_second_moment`)**: $\sum_{r \in \{-1,+1\}^d} Y(r, x)^2 = 2^d \|x\|_2^2$.
2. **Exact Fourth Moment (`rademacher_fourth_moment`)**: $\sum_{r \in \{-1,+1\}^d} Y(r, x)^4 = 2^d (3 \|x\|_2^4 - 2 \|x\|_4^4)$.
3. **Variance Bound (`rademacher_variance_bound`)**: $\sum_{r \in \{-1,+1\}^d} (Y(r, x)^2 - \|x\|_2^2)^2 \le 2 \cdot 2^d \|x\|_2^4$.
4. **Chebyshev Norm-Preservation (`jl_chebyshev_norm_preservation`)**: For any threshold $t \in \mathbb{Z}$, the number of Rademacher projections with $|Y(r, x)^2 - \|x\|_2^2| \ge |t|$ satisfies $\mathrm{badCount} \cdot t^2 \le 2 \cdot 2^d \|x\|_2^4$.

## 2. Proof Architecture

- **Coordinate-Splitting Induction**: Pairing $r_0 = +1$ and $r_0 = -1$ cancels all odd cross-terms via $(a+y)^2 + (-a+y)^2 = 2a^2 + 2y^2$ and $(a+y)^4 + (-a+y)^4 = 2a^4 + 12a^2 y^2 + 2y^4$, giving exact integer recurrences for both moments.
- **Variance & Chebyshev**: Expanding $(Y^2 - \|x\|_2^2)^2$ and applying `normFourth_nonneg` ($0 \le \|x\|_4^4$) yields $\mathrm{Var}(Y^2) \le 2\|x\|_2^4$; pointwise bounding the indicator $t^2 \cdot \mathbf{1}[(Y^2 - \|x\|_2^2)^2 \ge t^2]$ by $(Y^2 - \|x\|_2^2)^2$ establishes the Chebyshev tail bound constructively.
