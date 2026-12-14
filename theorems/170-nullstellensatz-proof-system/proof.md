# Proof of Theorem 170: Nullstellensatz Proof System (Soundness & Parity Degree Lower Bound)

## 1. Theorem Statements

Represent multilinear polynomials over $\{-1, +1\}^n$ as `Poly n = List (Int × (Fin n → Bool))`.

1. **Nullstellensatz Soundness (`nullstellensatz_soundness`)**: If a polynomial system $\{f_j(x) = 0\}$ admits a Nullstellensatz refutation $\sum_j p_j(x) f_j(x) = 1$ (valid on all $x \in \{-1, +1\}^n$), then no $x \in \{-1, +1\}^n$ simultaneously satisfies $f_j(x) = 0$ for all $j$.
2. **Design / Linear-Functional Barrier (`nullstellensatz_design_barrier`)**: If a linear functional $L : \mathrm{Poly}\,n 	o \mathbb{Z}$ satisfies $L(1) 
e 0$ and $L(p_j \cdot f_j) = 0$ for every multiplier $p_j$ with $\deg(p_j \cdot f_j) \le d$, then no Nullstellensatz refutation of degree $\le d$ exists.
3. **Parity Nullstellensatz Degree Lower Bound (`parity_nullstellensatz_degree_lower_bound`)**: For the parity contradiction $\prod_{i=1}^n x_i + 1 = 0$ over $\{-1, +1\}^n$, no Nullstellensatz refutation of multiplier degree $< n$ can be certified against the degree-$(n-1)$ pseudo-expectation (any refutation requires degree $\ge n$).

## 2. Proof Architecture

- **Soundness**: Evaluating $\sum_j p_j(x) f_j(x) = 1$ at any common root $x$ yields $0 = 1$, a contradiction.
- **Design Functional**: Defining the constant-term / uniform-cube expectation functional $L(p) = \sum_{x \in \{-1,+1\}^n} p(x)$ gives $L(1) = 2^n 
e 0$ while $L(q \cdot \chi_{[n]}) = 0$ for every polynomial $q$ of degree $< n$ by Walsh–Fourier orthogonality, yielding an unconditional degree lower bound.
