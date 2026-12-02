# Fortune's Theorem ($\mathbf{NP} \subseteq \mathbf{coNP}/\mathrm{poly} \implies \mathbf{coNP} \subseteq \mathbf{NP}$ / Sparse $\mathbf{coNP}$-Hardness)

## Historical Context

In 1979, Steven Fortune proved that if a sparse language $S$ is $\mathbf{coNP}$-hard under polynomial-time many-one reductions (equivalently, $\mathbf{NP}$-hard under $\le_m^p$ reductions to a co-sparse set), then $\mathbf{P} = \mathbf{NP}$. This strengthened Mahaney's Theorem (1982) in the co-nondeterministic direction and is a cornerstone of structural complexity theory on sparse hard sets.

## Proof Walkthrough

1. **Formula Substitution & Soundness (`Formula.eval_subst`)**:
   We formalize propositional formulas with variable substitution (`Formula.subst`), proving that evaluating a substituted formula under an assignment $\alpha$ equals evaluating the original formula under the induced assignment (`Formula.eval_subst`).

2. **Sparse Image Pigeonhole (`many_distinct_images_implies_sat`)**:
   If a self-reducibility tree of SAT subformulas produces strictly more than $B$ distinct non-trivial reduced formulas mapping into a sparse set of size $\le B$, the Pigeonhole Principle forces a collision $f(\varphi_1) = f(\varphi_2)$ between two distinct nodes, allowing Fortune's tree-pruning algorithm to prune redundant unsatisfiable branches (`fortuneStep_sound`).

3. **Polynomial-Time Decidability of SAT (`fortunes_theorem`)**:
   Iterating `fortuneStep` keeps the frontier of active formulas bounded by the sparsity bound $B$ at every variable depth, yielding a polynomial-time decision procedure that certifies satisfiability (`fortunes_theorem`).

## Lean 4 Formalization Mapping

- `Formula`, `Formula.subst`, `Formula.eval_subst`: Propositional formulas and substitution soundness.
- `many_distinct_images_implies_sat`: Sparse-set collision extraction via Pigeonhole Principle.
- `fortuneStep_sound`, `fortunes_theorem`: Soundness of tree pruning and polynomial-time SAT decision.
