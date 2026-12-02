# Proof Walkthrough & History — Theorem 19: Linearity Testing (The Blum–Luby–Rubinfeld Test)

## Historical Context

In 1990, Manuel Blum, Michael Luby, and Ronitt Rubinfeld introduced *property testing* by proving that linearity of a Boolean function $f : \mathbb{F}_2^n \to \mathbb{F}_2$ can be tested with just **3 queries**: pick $x, y \in \mathbb{F}_2^n$ uniformly at random and check whether $f(x) \oplus f(y) = f(x \oplus y)$. This 3-query linearity test became a cornerstone of Probabilistically Checkable Proofs (PCPs), including the exponential-length Hadamard PCP and Håstad's optimal 3-bit PCP.

In 1996, Bellare, Coppersmith, Håstad, Kiwi, and Sudan gave the celebrated discrete Fourier analysis proof yielding the **sharp constant-1 soundness bound**:
$$\min_{S \in \mathbb{F}_2^n} \Pr_{x \in \mathbb{F}_2^n}[f(x) \neq \langle S, x \rangle] \;\le\; \Pr_{x, y \in \mathbb{F}_2^n}[f(x) \oplus f(y) \neq f(x \oplus y)].$$

## Proof Architecture

All identities are proved in exact integer arithmetic (`Int` / `Nat`) with zero floating point or real analysis:

1. **Character Orthogonality (`char_orthogonality_zero`, `char_orthogonality_ne_zero`):**
   - For $\chi_S(x) = (-1)^{\langle S, x \rangle}$, $\sum_{S \in \mathbb{F}_2^n} \chi_S(0) = 2^n$, while for any $v \neq 0$ (with $v_i = 1$), flipping coordinate $i$ pairs up $+1$ and $-1$ terms so $\sum_{S \in \mathbb{F}_2^n} \chi_S(v) = 0$.
2. **Parseval's Identity (`parseval`):**
   - Defining unnormalized Fourier coefficients $\widehat{F}(S) = \sum_{x} (-1)^{f(x)} \chi_S(x) \in \mathbb{Z}$, expanding $\sum_S \widehat{F}(S)^2$ and applying character orthogonality yields $\sum_{S \in \mathbb{F}_2^n} \widehat{F}(S)^2 = (2^n)^2$.
3. **BLR Third-Moment Identity (`blr_third_moment`):**
   - Expanding $\sum_S \widehat{F}(S)^3 = \sum_{x, y, z} F(x) F(y) F(z) \sum_S \chi_S(x \oplus y \oplus z)$ leaves only $z = x \oplus y$, giving
     $$\sum_{S \in \mathbb{F}_2^n} \widehat{F}(S)^3 = 2^n \bigl((2^n)^2 - 2 \cdot \mathrm{blrFailCount}(f)\bigr).$$
4. **Completeness & Sharp Soundness (`blr_completeness`, `blr_soundness`):**
   - If $f(x) = \langle S, x \rangle$, then $\mathrm{blrFailCount}(f) = 0$.
   - Taking $S^* = \arg\max_S \widehat{F}(S)$, we have $\sum_S \widehat{F}(S)^3 \le \widehat{F}(S^*) \sum_S \widehat{F}(S)^2 = \widehat{F}(S^*) \cdot (2^n)^2$. Substituting $\widehat{F}(S^*) = 2^n - 2 \cdot \mathrm{linearDist}(f, S^*)$ and cancelling $2^n > 0$ yields $2^n \cdot \mathrm{linearDist}(f, S^*) \le \mathrm{blrFailCount}(f)$.

## Lean 4 Mapping

| Mathematical Result | Lean 4 Declaration |
|---|---|
| Character orthogonality ($\sum_S \chi_S(v)$) | `char_orthogonality_zero`, `char_orthogonality_ne_zero` |
| Parseval's identity ($\sum_S \widehat{F}(S)^2 = 4^n$) | `parseval` |
| Third-moment BLR identity | `blr_third_moment` |
| BLR completeness ($\mathrm{blrFailCount} = 0$) | `blr_completeness` |
| BLR sharp soundness ($2^n \cdot \mathrm{dist} \le \mathrm{failCount}$) | `blr_soundness` |
