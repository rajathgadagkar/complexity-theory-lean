# Low-Degree Testing & Local Self-Correction (Rubinfeld–Sudan)

## Historical Context

In 1996, **Ronitt Rubinfeld** and **Madhu Sudan** formalized the theory of **low-degree testing** and **local self-correction** in *"Robust Characterizations of Polynomials with Applications to Program Testing"* (SIAM Journal on Computing 25(2), 252–271), building on earlier algebraic PCP machinery (Babai–Fortnow–Lund 1991; Arora–Lund–Motwani–Sudan–Szegedy 1992). Shortly thereafter, **Sanjeev Arora** and **Madhu Sudan** (STOC 1997) proved the high-error low-degree testing theorem for the line-versus-point test, which became a central pillar of the PCP Theorem and modern locally testable and locally decodable codes (Reed–Muller codes).

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.LowDegreeTesting`), we formalize the algebraic foundations of low-degree testing and local self-correction over any finite field `FinField F`:

1. **Ruffini Synthetic Division & Univariate Root Bound (`upoly_root_bound`)**:
   Every univariate polynomial $p \in F[X]$ of degree $\le d$ (length $\le d + 1$) that vanishes at strictly more than $d$ distinct points of $F$ is identically zero.

2. **Lagrange Self-Correction Completeness (`self_correct_completeness`)**:
   Given $d + 1$ distinct nonzero interpolation nodes $t_1, \dots, t_{d+1} \in F$ and a polynomial $P : V \to F$ reconstructed at $t = 0$ by `lagrangeEvalZero K ts` along every affine line $t \mapsto x + t \cdot h$, the local self-corrector `selfCorrect` recovers $P(x)$ with zero error on every direction $h$.

3. **Rubinfeld–Sudan Local Self-Correction Soundness (`poly_self_correct_soundness`)**:
   For any oracle $f : V \to F$ disagreeing with a degree-$\le d$ polynomial $P$ on $\Delta = |\{y \in V : f(y) \neq P(y)\}|$ points of a finite vector space `domain`, if $h \mapsto x + t \cdot h$ is bijective on `domain` for each $t \in \mathrm{ts}$ (which holds for every $t \neq 0$ in a field), then `selfCorrect K addV scaleV f ts x h` fails to recover $P(x)$ on at most $|\mathrm{ts}| \cdot \Delta$ directions $h$:
   $$\bigl|\{h \in V : \mathrm{selfCorrect}(f, \mathrm{ts}, x, h) \neq P(x)\}\bigr| \le |\mathrm{ts}| \cdot \Delta.$$

4. **Unique Decoding Radius (`low_degree_unique_decoding`)**:
   If any two distinct low-degree polynomials disagree on at least $D$ points of `domain` (e.g., $D = (|F| - d)|F|^{m-1}$ by Schwartz–Zippel), and an oracle $f$ satisfies $\mathrm{dist}(f, P_1) + \mathrm{dist}(f, P_2) < D$, then $P_1 = P_2$ everywhere on `domain`.

## Proof Structure

1. **Ruffini Root Bound**: Constructive Ruffini division (`UPoly.ruffini`) proves $p(x) = (x - r) q(x) + p(r)$ over any `FinField F`; stripping the trailing zero of $q$ and inducting on $d$ proves `upoly_root_bound` without `Classical.choice`.
2. **Self-Correction Soundness**: If `selfCorrect` fails at direction $h$, then $f$ must disagree with $P$ at $x + t \cdot h$ for at least one $t \in \mathrm{ts}$. Bijectivity of $h \mapsto x + t \cdot h$ bounds each node's bad-direction count by $\Delta$, and a finite union bound over `ts` yields $|\mathrm{ts}| \cdot \Delta$.
3. **Unique Decoding**: Pointwise Hamming triangle inequality on `domain.filter` contradicts $\mathrm{dist}(f, P_1) + \mathrm{dist}(f, P_2) < D \le \mathrm{dist}(P_1, P_2)$.

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms**.
- Verified with `lean theorems/48-low-degree-testing-rubinfeld-sudan/Theorem.lean` (exit code 0, zero warnings).
