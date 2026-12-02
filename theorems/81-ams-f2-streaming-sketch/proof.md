# The Alon–Matias–Szegedy (AMS) $F_2$ Streaming Sketch

## Historical Context

In 1996 (journal version 1999), **Noga Alon, Yossi Matias, and Mario Szegedy** founded the theory of streaming algorithms by proving that the second frequency moment $F_2 = \sum_{i=1}^n f_i^2$ of a data stream can be $(1 \pm \varepsilon)$-approximated in $O(\varepsilon^{-2} \log n)$ space using a linear sketch $Z = \sum_{i=1}^n \sigma_i f_i$ with **4-wise independent** random signs $\sigma_i \in \{-1, +1\}$ (winning the 2005 Gödel Prize).

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.AMSStreaming`), we formalize 4-wise independent sign families (`FourWiseSignFamily`), the AMS linear sketch (`amsSketch`), and the second frequency moment (`F2`) in pure `Int` arithmetic, and prove:

1. **4-Tuple Sign Cancellation (`four_tuple_sum`)**:
   $\sum_{\sigma \in H} \sigma(i)\sigma(j)\sigma(k)\sigma(l) = |H|$ when $(i, j, k, l)$ pairs up into matching pairs, and $0$ otherwise.

2. **Unbiased Expectation (`ams_unbiased_expectation`)**:
   $\sum_{\sigma \in H} Z(\sigma)^2 = |H| \cdot F_2(f)$.

3. **Fourth Moment & Variance Bounds (`ams_fourth_moment_bound`, `ams_variance_bound`)**:
   $\sum_{\sigma \in H} Z(\sigma)^4 \le 3 |H| \cdot F_2(f)^2$, and consequently
   $$\sum_{\sigma \in H} (Z(\sigma)^2 - F_2(f))^2 \le 2 |H| \cdot F_2(f)^2.$$

4. **Chebyshev Concentration (`ams_chebyshev_bound`)**:
   For any $\varepsilon = \mathrm{num}/\mathrm{den} > 0$, the number of bad sign functions $\sigma \in H$ with $|Z(\sigma)^2 - F_2(f)| \ge \varepsilon F_2(f)$ satisfies
   $$|\mathrm{bad}| \cdot \mathrm{num}^2 \le |H| \cdot 2\,\mathrm{den}^2.$$

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms**.
- Verified with `lean theorems/81-ams-f2-streaming-sketch/Theorem.lean` (exit code 0, zero warnings).
