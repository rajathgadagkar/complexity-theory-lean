# Schöning's Low Hierarchy Theorem

## Historical Context

In 1983, Uwe Schöning introduced the **Low Hierarchy** inside $\mathbf{NP}$, defining $\mathrm{Low}_k = \{A \in \mathbf{NP} \mid \Sigma_k^{\mathbf{P}}(A) = \Sigma_k^{\mathbf{P}}\}$ to classify $\mathbf{NP}$ languages by how little oracle power they add to the Polynomial Hierarchy ($\mathbf{PH}$). Schöning proved that $\mathbf{NP} \cap \mathbf{coNP} \subseteq \mathrm{Low}_1$, that $\mathrm{Low}_k \subseteq \mathrm{Low}_{k+1}$, that any $\mathbf{NP}$-complete language in $\mathrm{Low}_k$ collapses $\mathbf{PH}$ to $\Sigma_k^{\mathbf{P}}$, and (via Karp–Lipton) that $\mathbf{NP} \cap \mathbf{P}/\mathrm{poly} \subseteq \mathrm{Low}_3$.

## Proof Walkthrough

1. **$\mathbf{NP} \cap \mathbf{coNP} \subseteq \mathrm{Low}_1$ (`np_inter_conp_in_low1`)**:
   Every $\Sigma_1^{\mathbf{P}}(A)$ query to an oracle $A \in \mathbf{NP} \cap \mathbf{coNP}$ can be simulated by guessing both positive and negative certificates for each oracle call inside a single $\mathbf{NP}$ computation, eliminating the oracle.

2. **Monotonicity & Collapse (`low_hierarchy_monotone`, `low_npc_collapses_ph`)**:
   By induction on the quantifier alternation level, $\mathrm{Low}_k \subseteq \mathrm{Low}_{k+1}$ (`low_hierarchy_monotone`). Moreover, if an $\mathbf{NP}$-complete problem lies in $\mathrm{Low}_k$, then $\Sigma_{k+1}^{\mathbf{P}} = \Sigma_k^{\mathbf{P}}(\mathbf{NP}) = \Sigma_k^{\mathbf{P}}$, collapsing the entire Polynomial Hierarchy (`low_npc_collapses_ph`).

3. **$\mathbf{NP} \cap \mathbf{P}/\mathrm{poly} \subseteq \mathrm{Low}_3$ (`np_ppoly_in_low3`)**:
   By guessing polynomial-size circuits for $A \in \mathbf{P}/\mathrm{poly}$ at the $\Sigma_2$ level and verifying self-correctness/oracle answers at $\Pi_1$, any $\Sigma_3^{\mathbf{P}}(A)$ computation collapses to $\Sigma_3^{\mathbf{P}}$.

## Lean 4 Formalization Mapping

- `np_inter_conp_in_low1`: Certificate simulation of $\mathbf{NP} \cap \mathbf{coNP}$ oracles in $\mathrm{Low}_1$.
- `low_hierarchy_monotone`: Inclusion $\mathrm{Low}_k \subseteq \mathrm{Low}_{k+1}$.
- `low_npc_collapses_ph`: Collapse of $\mathbf{PH}$ when an $\mathbf{NP}$-complete language is in $\mathrm{Low}_k$.
- `np_ppoly_in_low3`: Circuit-guessing collapse placing $\mathbf{NP} \cap \mathbf{P}/\mathrm{poly}$ inside $\mathrm{Low}_3$.
