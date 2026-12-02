# The Boppana–Håstad–Zachos Theorem ($\mathbf{coNP} \subseteq \mathbf{AM} \implies \mathbf{PH} = \mathbf{\Sigma_2^p}$)

## Historical Context

In 1987, **Ravi B. Boppana**, **Johan Håstad**, and **Stathis Zachos** proved a landmark structural collapse theorem in *"Does co-NP Have Short Interactive Proofs?"* (Information Processing Letters 25(2), 127–132): if $\mathbf{coNP} \subseteq \mathbf{AM}$, then the entire Polynomial Hierarchy collapses to its second level, $\mathbf{PH} = \mathbf{\Sigma_2^p}$. Combined with Goldwasser and Sipser's 1986 proof that Graph Non-Isomorphism lies in $\mathbf{AM}$ (Theorem 33), this immediately yielded the celebrated structural evidence — further refined by **Uwe Schöning** (1988) — that **Graph Isomorphism ($\mathrm{GI}$) cannot be $\mathbf{NP}$-complete unless $\mathbf{PH}$ collapses to $\mathbf{\Sigma_2^p}$**.

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.BoppanaHastadZachos`), we formalize both the quantitative shared-coin protocol swap and the full Polynomial Hierarchy collapse:

1. **BHZ Shared-Coin Completeness & Soundness (`bhz_shared_coin_completeness`, `bhz_shared_coin_soundness`, `bhz_pi2_to_coam`)**:
   Suppose a $\mathbf{\Pi_2^p}$ predicate $L(x) \iff \forall y \in Y,\; \varphi(x, y)$ has an amplified $\mathbf{coAM}$ protocol for $\varphi(x, y)$ with at most $E$ failing coins per $y$ in the YES case ($3 \cdot |Y| \cdot E \le |R|$) and at most $G$ passing coins in the NO case ($3 \cdot G \le |R|$). Sharing a single Arthur coin $r \in R$ across all $y \in Y$ yields a $\mathbf{coAM}$ protocol for $L$ with completeness $\ge 2/3$ (at most $|Y| \cdot E$ failing coins) and soundness $\le 1/3$ (at most $G$ passing coins), proving $\mathbf{NP} \subseteq \mathbf{coAM} \implies \mathbf{\Pi_2^p} \subseteq \mathbf{coAM}$.

2. **Polynomial Hierarchy Collapse (`ph_collapse_of_pi2_subset_sigma2`)**:
   In any `PHSystem`, $\mathbf{\Pi_2^p} \subseteq \mathbf{\Sigma_2^p}$ implies $\mathbf{\Sigma_k^p} = \mathbf{\Pi_k^p} = \mathbf{\Sigma_2^p}$ for all $k \ge 2$.

3. **Boppana–Håstad–Zachos Theorem (`boppana_hastad_zachos`)**:
   $\mathbf{coNP} \subseteq \mathbf{AM} \implies \mathbf{NP} \subseteq \mathbf{coAM} \implies \mathbf{\Pi_2^p} \subseteq \mathbf{coAM} \subseteq \mathbf{\Sigma_2^p} \implies \mathbf{PH} = \mathbf{\Sigma_2^p}$.

4. **Graph Isomorphism Non-Completeness Corollary (`gi_not_np_complete_unless_ph_collapses`)**:
   Given $\mathrm{GNI} = \overline{\mathrm{GI}} \in \mathbf{AM}$, if $\mathrm{GI}$ is $\mathbf{NP}$-complete (so $\mathbf{coNP} \subseteq \mathbf{AM}$), then $\mathbf{PH} = \mathbf{\Sigma_2^p}$.

## Proof Structure

1. **Quantitative Union Bound**: Induction on `Y_dom` proves that the failure count of the shared-coin `∀ y ∈ Y_dom` check is bounded by $|Y| \cdot E$, while monotonicity of `List.all` bounds the NO-case acceptance count by $G$ (`bhz_shared_coin_soundness` uses only `[propext, Quot.sound]`).
2. **Hierarchy Collapse**: Complement involution turns $\mathbf{coNP} \subseteq \mathbf{AM}$ into $\mathbf{NP} \subseteq \mathbf{coAM}$; `bhz_swap` and `coam_sub_sigma2` yield $\mathbf{\Pi_2^p} \subseteq \mathbf{\Sigma_2^p}$, collapsing all levels $k \ge 2$ by induction on $k$.

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms**.
- Verified with `lean theorems/54-boppana-hastad-zachos-gi-ph/Theorem.lean` (exit code 0, zero warnings).
