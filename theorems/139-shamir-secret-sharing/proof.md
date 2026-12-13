# Theorem 139: Shamir's $(t, n)$-Threshold Secret Sharing (1979)

## Overview

In 1979, Adi Shamir introduced a $(t, n)$-threshold secret sharing scheme based on polynomial interpolation over a finite field $\mathbb{F}$. A dealer encodes a secret $s \in \mathbb{F}$ as the constant term $P(0) = s$ of a random polynomial $P$ of degree $< t$ and distributes shares $(x_i, P(x_i))$ at $n$ distinct nonzero field elements $x_i$. Any $t$ shares uniquely reconstruct $s$, while any $t - 1$ shares reveal zero information about $s$.

## Formalized Results (`Theorem.lean`)

1. **Lagrange Interpolation (`lagrange_interpolates`)**: Over any field `F`, given any `Nodup` list of points `xs` and target values `ys`, the explicit Lagrange interpolating polynomial `lagrangePoly F xs ys` has length `≤ xs.length` (degree `< t`) and satisfies `evalPoly F (lagrangePoly F xs ys) x = ys x` for every `x ∈ xs`.
2. **Ruffini Root-Count Bound (`poly_zero_of_roots`)**: Any polynomial of length `≤ xs.length` that vanishes on every point of a `Nodup` list `xs` vanishes identically on the entire field `R`.
3. **Exact $t$-Reconstruction (`shamir_t_reconstruction`)**: For any degree-`< t` secret polynomial `P` and any `t` distinct share points `xs`, Lagrange interpolation recovers `P(0)` identically.
4. **Information-Theoretic $(t-1)$-Perfect Secrecy (`shamir_perfect_secrecy`)**: Given any `t - 1` distinct nonzero points `xs` (`0 ∉ xs`), any observed share values `ys`, and ANY candidate secret `s'`, there exists a degree-`< t` polynomial `P'` satisfying `P'(0) = s'` and `P'(a) = ys a` for all `a ∈ xs`, and `P'` is unique as a polynomial function.

## Proof Strategy

- Define a self-contained `Field R` structure and Horner polynomial evaluation `evalPoly`.
- Prove Ruffini synthetic division (`ruffiniDiv_spec`) and induct on the root list `xs` to establish `poly_zero_of_roots`.
- Construct `lagrangePoly` explicitly from linear-factor products `prodLin` and prove exact interpolation at all nodes.
- Derive `shamir_t_reconstruction` by applying `poly_zero_of_roots` to `L - P`, and derive `shamir_perfect_secrecy` by interpolating `0 :: xs` with `0 ↦ s'`.
