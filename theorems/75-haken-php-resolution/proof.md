# Haken's Resolution Lower Bound for the Pigeonhole Principle

## Historical Context

In 1985, **Armin Haken** proved the first super-polynomial (exponential) lower bound in propositional proof complexity by showing that any Resolution refutation of the Pigeonhole Principle $\mathrm{PHP}_n^{n+1}$ requires exponential size. Later, **Eli Ben-Sasson** and **Avi Wigderson** (1999/2001) distilled Haken's critical-assignment bottleneck into a clean clause-width lower bound: every Resolution refutation of $\mathrm{PHP}_n^{n+1}$ must contain a clause with at least $(n+1)/3$ distinct literals.

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.HakenPHP`), we formalize $\mathrm{PHP}_n^{n+1}$ (`phpCNF n`), critical assignments (`CritAssign n i_miss`), and tree-like Resolution (`ResProof`, `Valid`, `Clause.setWidth`), and prove:

1. **Critical-Assignment Swap & Hole Lemma (`CritAssign.swap_eval_eq_or_hole`)**:
   Swapping the unassigned pigeon $i_{\mathrm{miss}}$ with $i_{\mathrm{new}} \neq i_{\mathrm{miss}}$ changes the truth value of a literal $\ell$ only if $\ell$ belongs to the hole $j_{\mathrm{new}}$ assigned to $i_{\mathrm{new}}$.

2. **Complement Width Lower Bound (`clause_width_ge_complement_crit`)**:
   For any clause $C$ falsified by at least one critical assignment,
   $$C.\mathrm{setWidth} \ge (n + 1) - |\mathrm{critPigeons}\,n\,C|.$$

3. **Tree-Splitting Lemma (`exists_mid_crit`)**:
   Since every axiom of $\mathrm{PHP}_n^{n+1}$ has $|\mathrm{critPigeons}\,n\,C| \le 1$, the empty clause has $|\mathrm{critPigeons}\,n\,[]| = n + 1$, and resolution steps are subadditive, every refutation contains a subproof $Q$ with
   $$T \le |\mathrm{critPigeons}\,n\,Q.\mathrm{concl}| \le 2T \quad (T = \lfloor (n+1)/3 \rfloor).$$

4. **Haken's Width Lower Bound (`haken_php_width_lower_bound`)**:
   For every $n \ge 2$ and every valid Resolution refutation $P$ of `phpCNF n` (`P.concl = []`),
   $$P.\mathrm{width} \ge \left\lfloor \frac{n + 1}{3} \right\rfloor.$$

## Proof Structure

1. **Pigeonhole CNF**: Variables `var n i j = i * n + j` encode pigeon $i \in \{0,\dots,n\}$ in hole $j \in \{0,\dots,n-1\}$, with pigeon clauses $P_i$ and hole clauses $H_{i_1, i_2, j}$.
2. **Critical Measure**: Each pigeon clause $P_i$ is falsified only by $i$-critical assignments ($|\mathrm{critPigeons}| \le 1$), while hole clauses are satisfied by all critical assignments ($|\mathrm{critPigeons}| = 0$).
3. **Subadditivity & Width Extraction**: Walking down the refutation tree to a clause with $T \le |\mathrm{critPigeons}| \le 2T$ leaves at least $(n+1) - 2T \ge T$ non-critical pigeons; swapping each into the critical assignment witnesses $T$ distinct hole indices, hence $T$ distinct literals in $Q.\mathrm{concl}$.

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms**.
- Verified with `lean theorems/75-haken-php-resolution/Theorem.lean` (exit code 0, zero warnings).
