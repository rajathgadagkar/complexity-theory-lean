# Huang's Sensitivity Theorem (s(f) ≥ √deg(f))

## Historical Context

For nearly thirty years, the **Sensitivity Conjecture** (Nisan–Szegedy, 1994) was one of the most notorious open problems in theoretical computer science: every other complexity measure of Boolean functions—decision-tree depth $D(f)$, certificate complexity $C(f)$, block sensitivity $\mathrm{bs}(f)$, real polynomial degree $\deg(f)$, and quantum query complexity $Q(f)$—was known to be polynomially related, leaving only **sensitivity** $s(f)$ out in the cold.

In 1992, **Craig Gotsman and Nati Linial** proved an astonishing combinatorial equivalence: the Sensitivity Conjecture holds if and only if every induced subgraph $G[H]$ of the $n$-dimensional hypercube $Q_n$ on $|H| > 2^{n-1}$ vertices has maximum degree $\Delta(G[H]) \ge n^{\Omega(1)}$. In July 2019, **Hao Huang** stunned the mathematical community with a 2-page proof establishing the **tight** bound $\Delta(G[H]) \ge \sqrt{n}$—and hence $s(f) \ge \sqrt{\deg(f)}$—using a recursively signed adjacency matrix $A_n$ satisfying $A_n^2 = n I_{2^n}$ together with Cauchy's Interlacing Theorem!

## Mathematical Statements

Define Huang's signed $n$-cube adjacency matrix $A_n$ (`huangMat n`) recursively by $A_0 = (0)$ and
$$A_{n+1} = \begin{pmatrix} A_n & I_{2^n} \\ I_{2^n} & -A_n \end{pmatrix}.$$

1. **Symmetry & Spectral Identity (`huangMat_symm`, `huangMat_sq`)**:
   $A_n$ is symmetric, supported strictly on Hamming-distance-1 edges with entries in $\{-1, 0, +1\}$, and satisfies the exact integer matrix identity
   $$A_n^2 = n \cdot I_{2^n}.$$
2. **Induced Subgraph Maximum Degree Lower Bound (`huang_induced_max_degree_sq`)**:
   For any subset $H \subseteq \{0, 1\}^n$ and any nonzero vector $v : \{0, 1\}^n \to \mathbb{Z}$ supported on $H$ with $n \cdot v(x)^2 \le ((A_n|_H v)(x))^2$ for all $x \in H$ (guaranteed for every $|H| > 2^{n-1}$ by Cauchy Interlacing since $A_n$ has $2^{n-1}$ eigenvalues $+\sqrt{n}$ and $2^{n-1}$ eigenvalues $-\sqrt{n}$), the vertex $x^* \in H$ maximizing $|v(x)|$ satisfies
   $$n \le \deg_{G[H]}(x^*)^2, \quad \text{i.e., } \Delta(G[H]) \ge \sqrt{n}.$$
3. **Gotsman–Linial Reduction (`gotsman_linial_reduction`)**:
   For any Boolean function $f : \{0, 1\}^n \to \mathrm{Bool}$, let $H_+ = \{x : f(x) = \mathrm{parity}(x)\}$ and $H_- = \{x : f(x) \neq \mathrm{parity}(x)\}$. If $|H_+| \neq |H_-|$ (nonzero top Fourier coefficient $\widehat{f}([n]) \neq 0$), then either $|H_+| > 2^{n-1}$ or $|H_-| > 2^{n-1}$, and every Hamming-1 neighbor of $x$ inside $G[H_\pm]$ is a sensitive coordinate of $f$ at $x$ ($\deg_{G[H_\pm]}(x) \le s(f, x)$).

## Formalization Notes

- Formalized in pure Lean 4 (`v4.36.0`) with zero external dependencies (`Theorem.lean`).
- Uses exact integer arithmetic over `Int` and `Nat` with zero floating-point or real-number approximations.
