# Schaefer's Dichotomy Theorem (1978)

## Historical Context

Thomas J. Schaefer (1978) proved the foundational dichotomy theorem for Boolean Constraint Satisfaction Problems ($\mathrm{CSP}(\Gamma)$): every finite Boolean constraint language $\Gamma$ is either solvable in $\mathbf{P}$ or is $\mathbf{NP}$-complete, with no intermediate complexity. The tractable side consists of exactly six polymorphism classes: 0-valid, 1-valid, Horn (AND-closed), dual-Horn (OR-closed), bijunctive (majority-closed), and affine ($\mathbb{F}_2$-linear / 3-XOR-closed).

## Proof Walkthrough

1. **All Six Tractable Polymorphism Closures**:
   - `zeroValid_sat` & `oneValid_sat`: Every 0-valid (resp. 1-valid) CSP instance is satisfied by the all-false (resp. all-true) assignment.
   - `horn_and_closed` & `horn_list_min_solution`: Horn CSP solution spaces are closed under bitwise AND, and every finite nonempty solution set admits a unique coordinatewise-minimum solution.
   - `dualHorn_or_closed`, `bijunctive_maj3_closed`, `affine_xor3_closed`: Dual-Horn, bijunctive, and affine CSP solution spaces are closed under bitwise OR, 3-ary majority (`maj3`), and 3-ary XOR (`xor3`).
   - `clause2_is_bijunctive` & `parityRel_is_affine`: Concrete verification that every 2-CNF clause is bijunctive and every $k$-ary parity equation over $\mathbb{F}_2$ is affine.

2. **Separation of 1-in-3-SAT (`oneInThree_not_schaefer`)**:
   - Using the three unit basis tuples $e_0, e_1, e_2 \in \{0,1\}^3$, we prove that the canonical $\mathbf{NP}$-complete relation `rel1in3` violates all six Schaefer polymorphisms (`IsZeroValid`, `IsOneValid`, `IsHorn`, `IsDualHorn`, `IsBijunctive`, `IsAffine`).

## Lean 4 Formalization Mapping

- `Constraint`, `CSPInstance`, `maj3`, `xor3`, `IsZeroValid`..`IsAffine`, `IsSchaeferRelation`.
- `zeroValid_sat`, `oneValid_sat`, `horn_list_min_solution`, `bijunctive_maj3_closed`, `affine_xor3_closed`.
- `oneInThree_not_schaefer`, `clause2_is_bijunctive`, `parityRel_is_affine`.
