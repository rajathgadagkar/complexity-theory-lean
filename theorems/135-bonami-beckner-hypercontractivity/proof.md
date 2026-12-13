# Theorem 135: Bonami–Beckner (2,4)-Hypercontractivity Inequality (1970 / 1975)

## Overview

Independently discovered by Aline Bonami (1970) and William Beckner (1975), the **(2,4)-Hypercontractivity Inequality** is a cornerstone of Boolean Fourier analysis and theoretical computer science (underpinning KKL, Friedgut's junta theorem, and hardness of approximation). For any degree-$d$ multilinear polynomial $f : \{-1, +1\}^n \to \mathbb{R}$, it states that $\mathbb{E}[f^4] \le 9^d (\mathbb{E}[f^2])^2$, equivalently $\|f\|_4 \le 3^{d/2} \|f\|_2$.

## Formalized Results (`Theorem.lean`)

1. **Boolean-Cube Cauchy–Schwarz Inequality (`cubeSum_cauchy_schwarz`)**: For any integer-valued functions `f, g : (Fin n → Bool) → Int` over the Boolean cube,
   $$(\sum_x f(x) g(x))^2 \le (\sum_x f(x)^2)(\sum_x g(x)^2).$$
2. **Bonami–Beckner (2,4)-Hypercontractivity (`bonami_beckner_2_4`)**: For every multilinear polynomial `f` of degree at most `d` (inductively characterized by `HasDeg n d f` via Shannon-Fourier splitting $f(x_0, x') = g(x') + x_0 h(x')$ with $\deg(g) \le d$ and $\deg(h) \le d - 1$),
   $$2^n \sum_{x \in \{0,1\}^n} f(x)^4 \le 9^d \left(\sum_{x \in \{0,1\}^n} f(x)^2\right)^2.$$
   Clearing the denominator $2^{2n}$ eliminates real numbers and square roots while remaining mathematically identical to $\mathbb{E}[f^4] \le 9^d (\mathbb{E}[f^2])^2$.

## Proof Strategy

- Prove `cubeSum_cauchy_schwarz` via the non-negativity of $\sum_x (A g(x) - C f(x))^2 = A(AB - C^2)$ where $A = \sum f^2$, $B = \sum g^2$, $C = \sum fg$.
- Induct on `HasDeg n d f`. In the inductive step $f(x_0, x') = g(x') + x_0 h(x')$:
  - Exact parity cancellation gives $\sum f^2 = 2(U + V)$ and $\sum f^4 = 2(\sum g^4 + 6\sum g^2 h^2 + \sum h^4)$.
  - Apply `cubeSum_cauchy_schwarz` to $g^2$ and $h^2$ to obtain $C^2 \le A \cdot B \le (3 \cdot 9^d U V)^2$, hence $C \le 3 \cdot 9^d U V$ and $6 C \le 2 \cdot 9^{d+1} U V$.
  - Combine with $A \le 9^{d+1} U^2$ and $B \le 9^d V^2 \le 9^{d+1} V^2$ to conclude $A + 6C + B \le 9^{d+1}(U + V)^2$.
