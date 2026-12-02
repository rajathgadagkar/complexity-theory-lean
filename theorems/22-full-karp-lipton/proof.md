# Proof Walkthrough & History — Theorem 22: The Full Karp–Lipton Theorem ($\mathbf{NP} \subseteq \mathbf{P/poly} \implies \mathbf{PH} = \mathbf{\Sigma_2^p}$)

## Historical Context

In 1980, Richard M. Karp and Richard J. Lipton proved one of the most influential conditional collapse theorems in complexity theory: **if $\mathbf{NP}$ has polynomial-size circuits ($\mathbf{NP} \subseteq \mathbf{P/poly}$), then the entire Polynomial Hierarchy collapses to its second level ($\mathbf{PH} = \mathbf{\Sigma_2^p}$)**.

This theorem explains why complexity theorists strongly conjecture $\mathbf{NP} \not\subseteq \mathbf{P/poly}$ (the non-uniform strengthening of $\mathbf{P} \neq \mathbf{NP}$), and it provides a central tool in circuit lower bounds—for instance, Kannan's Theorem uses Karp–Lipton as a case split to prove that $\mathbf{\Sigma_2^p}$ contains languages requiring circuits of size $> n^k$.

## Proof Architecture

1. **Self-Certifying SAT Decision-to-Search (`Formula.eval_subst`, `searchSAT_complete`):**
   - Constructively proves (with **zero `Classical.choice`**) that for any formula $\varphi$ on variables $< n$ and any decision oracle $C$ accurate on prefix restrictions of $\varphi$, the greedy $n$-step self-reduction `searchSAT C n φ` returns a genuine satisfying assignment whenever $\varphi$ is satisfiable.
2. **The Karp–Lipton Quantifier Swap (`karp_lipton_quantifier_swap`):**
   - Proves (also with **zero `Classical.choice`**) that whenever a candidate decider class $\mathcal{C}$ contains an accurate SAT decider $C^*$ for a family $\{\Phi(y)\}_{y \in Y}$,
     $$(\forall y,\; \mathrm{IsSat}(\Phi(y))) \;\Longleftrightarrow\; (\exists C \in \mathcal{C},\; \forall y,\; \Phi(y)(\mathrm{searchSAT}\,C\,n\,(\Phi(y))) = \mathrm{true}).$$
   - The key insight is **self-certification**: in the backward direction, evaluating $\Phi(y)$ directly on the candidate witness `searchSAT C n (Φ y)` certifies satisfiability without ever needing to verify that $C$ is a correct SAT circuit! Thus $\forall y \exists z$ ($\mathbf{\Pi_2^p}$) collapses into $\exists C \forall y$ ($\mathbf{\Sigma_2^p}$).
3. **Inductive Polynomial Hierarchy Collapse (`ph_collapse_of_pi2_subset_sigma2`, `karp_lipton_theorem`):**
   - Proves by induction on $k \ge 2$ that $\mathbf{\Pi_2^p} \subseteq \mathbf{\Sigma_2^p}$ forces $\mathbf{\Sigma_k^p} = \mathbf{\Pi_k^p} = \mathbf{\Sigma_2^p}$ for all $k \ge 2$, and hence $\mathbf{PH} = \mathbf{\Sigma_2^p}$.

## Lean 4 Mapping

| Mathematical Result | Lean 4 Declaration |
|---|---|
| Substitution commutes with formula evaluation | `Formula.eval_subst` |
| Completeness of greedy SAT self-reduction | `searchSAT_complete` |
| Self-certifying $\mathbf{\Pi_2} \leftrightarrow \mathbf{\Sigma_2}$ quantifier swap | `karp_lipton_quantifier_swap` |
| Inductive collapse $\mathbf{\Pi_2^p} \subseteq \mathbf{\Sigma_2^p} \implies \mathbf{PH} = \mathbf{\Sigma_2^p}$ | `ph_collapse_of_pi2_subset_sigma2` |
| Full Karp–Lipton Theorem ($\mathbf{NP} \subseteq \mathbf{P/poly} \implies \mathbf{PH} = \mathbf{\Sigma_2^p}$) | `karp_lipton_theorem` |
