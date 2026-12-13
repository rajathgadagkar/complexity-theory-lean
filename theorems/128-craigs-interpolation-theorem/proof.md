# Craig's Interpolation Theorem for Propositional Logic (1957)

## Historical Context

William Craig (1957) proved that whenever an implication $A \to B$ is logically valid, there exists an interpolant formula $I$ built solely from the non-logical vocabulary common to $A$ and $B$ such that both $A \to I$ and $I \to B$ are valid. Propositional Craig interpolation is the foundation of feasible interpolation in proof complexity and symbolic model checking.

## Proof Walkthrough

1. **Boolean Substitution & Variable Projection (`Form.subst`, `Form.elimVar`)**:
   - Define $\mathrm{elimVar}(v, \varphi) = \varphi[v := \bot] \lor \varphi[v := \top]$.
   - Prove `Form.eval_subst`: substituting constant $b$ for $v$ evaluates identically to updating the valuation at $v$ to $b$.
   - Prove `Form.valid_imp_elimVar`: $A \to \mathrm{elimVar}(v, A)$ is always a tautology.
   - Prove `Form.valid_elimVar_imp`: if $v \notin \mathrm{vars}(B)$ and $A \to B$ is valid, then $\mathrm{elimVar}(v, A) \to B$ is valid.

2. **Iterated Variable Elimination (`craig_interpolation_propositional`)**:
   - Let `extra` be the list of variables occurring in $A$ but not in $B$.
   - Eliminating every variable in `extra` via `Form.elimVars extra A` yields an explicit interpolant $I$ satisfying $\models A \to I$, $\models I \to B$, and $\mathrm{vars}(I) \subseteq \mathrm{vars}(A) \cap \mathrm{vars}(B)$.

## Lean 4 Formalization Mapping

- `Form`, `Form.eval`, `Form.vars`, `Form.Valid`, `Form.subst`, `Form.elimVar`, `Form.elimVars`.
- `craig_interpolation_propositional`.
