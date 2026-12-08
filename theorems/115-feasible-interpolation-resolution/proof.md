# Krajíček–Pudlák–Sgall Feasible Interpolation for Resolution (1995/1997)

## Historical Context

Jan Krajíček (1997) and Pavel Pudlák (1997) proved that Resolution admits **feasible interpolation**: from any size-$S$ Resolution refutation of a split unsatisfiable CNF $A(\vec{p}, \vec{q}) \land B(\vec{p}, \vec{r})$ (with shared variables $\vec{p}$ and disjoint private variables $\vec{q}, \vec{r}$), one can extract a Boolean circuit $I(\vec{p})$ of size $S$ separating $\exists \vec{q}\,A(\vec{p}, \vec{q})$ from $\exists \vec{r}\,B(\vec{p}, \vec{r})$.

## Proof Walkthrough

1. **Constructive Interpolant Extraction (`extractInterp`, `extractInterp_size`)**:
   - Assign `const true` to $A$-axioms and `const false` to $B$-axioms.
   - On resolution over an $A$-private pivot $q_j$, take `and I₁ I₂`; over a $B$-private pivot $r_k$, take `or I₁ I₂`; over a shared pivot $p_i$, take `ite i I₂ I₁`.
   - Structurally, `(extractInterp π).size = π.size` identically.

2. **Inductive Soundness (`interp_invariant`, `feasible_interpolation_resolution`)**:
   - By induction on the Resolution tree $\pi$, for every derived clause $C$: if $A(\alpha_p, \alpha_q)$ holds and `evalA C αp αq = false`, then `I(αp) = false`; dually if $B(\alpha_p, \alpha_r)$ holds and `evalB C αp αr = false`, then `I(αp) = true`.
   - Specializing to $C = []$ (where `evalA [] = evalB [] = false`) yields the full feasible interpolation theorem.

## Lean 4 Formalization Mapping

- `SplitVar`, `SLit`, `SClause`, `evalA`, `evalB`, `ResProof`, `InterpCircuit`, `extractInterp`.
- `extractInterp_size`, `interp_invariant`, `feasible_interpolation_resolution`.
