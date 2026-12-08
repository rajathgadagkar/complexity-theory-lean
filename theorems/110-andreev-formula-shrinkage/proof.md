# Andreev's Formula Shrinkage & Universal Function Framework (1987)

## Historical Context

A. E. Andreev (1987) proved an $\Omega(n^{5/2 - o(1)})$ De Morgan formula lower bound by composing a hard truth table $f : \{0,1\}^k \to \{0,1\}$ with $k$ disjoint parity blocks (`andreevFn k m f`) and applying Subbotovskaya's (1961) random restriction shrinkage to De Morgan formulas.

## Proof Walkthrough

1. **Simplified Restriction Soundness & Monotonicity (`restrict_sound`, `restrict_leafSize_le_live`)**:
   - Smart constructors `mkAnd` and `mkOr` implement constant-folding under partial restrictions $\rho : \mathrm{Fin}\ n \to \mathrm{Option}\ \mathrm{Bool}$, preserving semantics identically while keeping surviving leaf size $\le \mathrm{liveLeaves}(\rho, \varphi)$.

2. **Subbotovskaya Sibling Elimination (`subbotovskaya_annihilation_and`, `subbotovskaya_annihilation_or`)**:
   - Whenever a literal is fixed to its gate's annihilator (`false` for $\land$, `true` for $\lor$), constant-folding eliminates the entire sibling subtree $r$ (reducing leaf size to $0$).

3. **Andreev Restriction Recovery (`andreev_restriction_recovers_f`)**:
   - For any choice of one live variable `live b` per parity block $b \in \mathrm{Fin}\ k$, restricting any De Morgan formula $\varphi$ computing `andreevFn k m f` by `andreevRestr live` and collapsing block indices yields a $k$-variable De Morgan formula $\psi$ computing $f$ exactly with `ψ.leafSize ≤ (φ.restrict (andreevRestr live)).leafSize`.

## Lean 4 Formalization Mapping

- `DMFormula`, `mkAnd`, `mkOr`, `DMFormula.restrict`, `restrict_sound`, `restrict_leafSize_le_live`.
- `subbotovskaya_annihilation_and`, `subbotovskaya_annihilation_or`.
- `andreevFn`, `andreevRestr`, `collapseToBlocks`, `andreev_restriction_recovers_f`.
