# The Aaronson–Wigderson Algebrization Barrier

## Historical Context

After Baker, Gill, and Solovay (1975, Theorem 14) proved that purely relativizing techniques cannot resolve $\mathbf{P}$ vs. $\mathbf{NP}$, interactive proofs and **arithmetization** ($\mathbf{IP} = \mathbf{PSPACE}$, Theorem 35; $\mathbf{MIP} = \mathbf{NEXP}$) broke through the relativization barrier — raising hopes that algebraic techniques might settle $\mathbf{P}$ vs. $\mathbf{NP}$. In 2008, **Scott Aaronson** and **Avi Wigderson** (*"Algebrization: A New Barrier in Complexity Theory"*, STOC 2008 / ACM TOCT 1(1), 2009) proved that arithmetization faces a deeper obstacle: the **algebrization barrier**. When an oracle $A : \{0, 1\}^n \to \{0, 1\}$ is accompanied by its **multilinear low-degree extension** $\widetilde{A} : \mathbb{F}^n \to \mathbb{F}$, every known arithmetization proof *algebrizes*, yet $\mathbf{P} \neq \mathbf{NP}$ **does not algebrize**!

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.Algebrization`), we formalize the multilinear extension and structural barrier core of Aaronson–Wigderson from first principles:

1. **Multilinear Low-Degree Extension (`mle`, `mle_agrees_on_hypercube`)**:
   For any Boolean oracle $A : \{0, 1\}^n \to \{0, 1\}$, define the Lagrange multilinear extension over $\mathbb{Z}$ (which reduces modulo $p$ to every finite field $\mathbb{F}_p$):
   $$\widetilde{A}(z_1, \dots, z_n) = \sum_{x \in \{0, 1\}^n} A(x) \prod_{i=1}^n \bigl(x_i z_i + (1 - x_i)(1 - z_i)\bigr).$$
   We prove exact hypercube agreement: $\widetilde{A}(z) = A(z)$ for every $z \in \{0, 1\}^n$.

2. **Point-Oracle Extension & Coordinate Vanishing (`mle_point_eval`, `eqPoly_zero_of_mismatch`)**:
   For a point oracle $A_w(x) = \mathbf{1}_{x = w}$, $\widetilde{A_w}(z) = \mathrm{eqPoly}(w, z)$, which vanishes identically whenever any coordinate $z_i \in \{0, 1\}$ disagrees with $w_i$.

3. **Algebrizing Collapse & Barrier (`algebrizing_collapse_pspace`, `p_ne_np_does_not_algebrize`)**:
   Relative to a $\mathbf{PSPACE}$-complete oracle $A_0$ whose low-degree extension $\widetilde{A_0}$ is also computable in $\mathbf{PSPACE}$ (such as $\mathrm{TQBF}$), $\mathbf{P}^{\widetilde{A_0}} = \mathbf{NP}^{\widetilde{A_0}} = \mathbf{PSPACE}$. Consequently, no algebrizing separation ($\forall A,\; \mathbf{NP}^{\widetilde{A}} \not\subseteq \mathbf{P}^{\widetilde{A}}$) can exist — both proved with **zero Lean axioms**!

## Proof Structure

1. **Lagrange Basis Orthogonality**: Induction on vector length proves `eqPoly_on_hypercube` ($\mathrm{eqPoly}(x, z) = 1$ iff $x = z$, else $0$), and `sumInt_indicator` over `allVecs n` yields `mle_agrees_on_hypercube` and `mle_point_eval`.
2. **Algebrization Barrier**: Instantiating `tqbf_oracle` collapses $\mathbf{P}^{\widetilde{A_0}} = \mathbf{NP}^{\widetilde{A_0}}$, refuting any universal algebrizing separation.

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms**.
- Verified with `lean theorems/57-aaronson-wigderson-algebrization/Theorem.lean` (exit code 0, zero warnings).
