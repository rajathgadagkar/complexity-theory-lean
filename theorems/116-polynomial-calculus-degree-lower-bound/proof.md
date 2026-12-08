# Polynomial Calculus Degree Lower Bound Framework (1996–1998)

## Historical Context

Clegg, Edmonds, and Impagliazzo (1996) introduced **Polynomial Calculus (PC)** as an algebraic propositional proof system over a ring/field, and Razborov (1998) and Grigoriev (1998) established linear $\Omega(n)$ degree lower bounds via degree-$d$ **pseudo-expectation** ($R$-operator) linear functionals.

## Proof Walkthrough

1. **Syntactic Degree & Soundness (`pc_deriv_deg_le`, `pc_sound`, `pc_no_refutation_of_root`)**:
   - Every polynomial derived in `PCDeriv Axioms d` has degree $\le d$ and vanishes on every common root $\alpha$ of `Axioms`.

2. **Pseudo-Expectation Lower Bound (`pc_deriv_vanishes_pseudoExp`, `pc_degree_lower_bound`)**:
   - Any degree-$d$ pseudo-expectation `PE : PseudoExpectation n d Axioms` (a linear functional with `E(1) ≠ 0`, vanishing on all axioms of degree $\le d$ and closed under variable multiplication up to degree $d$) vanishes on every polynomial derivable in degree-$d$ PC, ruling out any degree-$d$ refutation.

3. **Minimum Axiom Degree Corollary (`pc_no_refutation_below_min_axiom_deg`)**:
   - Evaluating at the zero vector $\vec{0}$ witnesses that no degree-$d$ PC refutation exists when every axiom has degree $> d$.

## Lean 4 Formalization Mapping

- `Poly`, `Poly.eval`, `Poly.deg`, `PCDeriv`, `pc_deriv_deg_le`, `pc_sound`.
- `PseudoExpectation`, `pc_deriv_vanishes_pseudoExp`, `pc_degree_lower_bound`, `pc_no_refutation_below_min_axiom_deg`.
