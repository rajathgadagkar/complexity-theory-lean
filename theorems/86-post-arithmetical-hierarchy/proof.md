# Post's Arithmetical Hierarchy Theorem

## Historical Context

In 1943–1944, **Stephen C. Kleene** and **Emil L. Post** introduced the Arithmetical Hierarchy ($\Sigma_n^0, \Pi_n^0, \Delta_n^0$) classifying arithmetical predicates by alternating unbounded quantifiers, and Post proved that the hierarchy is strict at every level and coincides with finite iterations of the Turing jump ($0^{(n)}$).

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.PostArithmeticalHierarchy`), we formalize `ArithBase`, `InSigma`, `InPi`, `InDelta`, and `UniversalSigma`, and prove:

1. **Quantifier Duality & Hierarchy Inclusion (`sigma_pi_duality`, `sigma_subset_next`)**:
   `InSigma B k P ↔ InPi B k (fun x => ¬ P x)` and `InSigma B k P → InSigma B (k + 1) P`.

2. **Strict Hierarchy Separation (`arithmetical_hierarchy_proper`)**:
   For any level `k` with a universal $\Sigma_k^0$ predicate `U`, the diagonal predicate `diag x := ¬ U.Univ x x` satisfies `diag ∈ Π_k^0 \ Σ_k^0` and `diag ∈ Σ_{k+1}^0 \ Σ_k^0`, proving $\Sigma_k^0 \subsetneq \Sigma_{k+1}^0$ and $\Pi_k^0 \subsetneq \Pi_{k+1}^0$.

3. **Post's Jump Theorem (`post_sigma_succ_implies_re_jump`)**:
   Every $\Sigma_{k+1}^0$ predicate is recursively enumerable relative to the $k$-th Turing jump (`RERelJump B k P`).

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms**.
- Verified with `lean theorems/86-post-arithmetical-hierarchy/Theorem.lean` (exit code 0, zero warnings).
