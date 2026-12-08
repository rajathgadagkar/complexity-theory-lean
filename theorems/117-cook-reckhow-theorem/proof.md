# The Cook–Reckhow Theorem (1979)

## Historical Context

Stephen Cook and Robert Reckhow (1979) founded propositional proof complexity by proving that a **polynomially bounded propositional proof system** exists if and only if $\mathrm{TAUT} \in \mathbf{NP}$, and hence (by $\mathbf{coNP}$-completeness of $\mathrm{TAUT}$) if and only if $\mathbf{NP} = \mathbf{coNP}$.

## Proof Walkthrough

1. **Polynomial Bound Closure (`polyBound_comp_ge`)**:
   - The composition of two polynomial bounds `B₂.eval (B₁.eval n)` is bounded above by `(B₂.comp B₁).eval n`.

2. **Cook–Reckhow Equivalence for $\mathrm{TAUT}$ (`cook_reckhow_taut_iff`)**:
   - A polynomially bounded propositional proof system for `TAUT` directly supplies an `NPVerifier` for `TAUT`; conversely, an `NPVerifier` for `TAUT` defines a sound, complete, polynomially bounded proof system by gating acceptance on the certificate size bound.

3. **$\mathbf{NP} = \mathbf{coNP}$ Equivalence (`cook_reckhow_np_eq_conp`)**:
   - Given `coNP TAUT` and polynomial-size many-one reductions from every $L \in \mathbf{coNP}$ to `TAUT`, a polynomially bounded proof system for `TAUT` exists iff every $L \in \mathbf{coNP}$ admits an `NPVerifier`.

## Lean 4 Formalization Mapping

- `PolyBound`, `PolyBound.comp`, `polyBound_comp_ge`.
- `PropProofSystem`, `IsPolyBounded`, `HasNPVerifier`, `PolyReduction`.
- `cook_reckhow_taut_iff`, `cook_reckhow_np_eq_conp`.
