# Proof Walkthrough & History — Theorem 23: Kannan's Theorem & Meyer's Theorem

## Historical Context

- **Meyer's Theorem (1980, recorded in Karp–Lipton 1980):** Albert Meyer proved that if $\mathbf{EXP} \subseteq \mathbf{P/poly}$, then $\mathbf{EXP} = \mathbf{\Sigma_2^p}$ (and in fact $\mathbf{EXP} = \mathbf{MA}$ by Babai–Fortnow–Nisan–Wigderson, 1993). The key insight is that a deterministic exponential-time computation is uniquely determined by local 3-cell transition constraints on its computation tableau.
- **Kannan's Theorem (1982):** Ravi Kannan proved the first fixed-polynomial circuit lower bound inside the second level of the Polynomial Hierarchy: for every fixed $k \in \mathbb{N}$, $\mathbf{\Sigma_2^p} \not\subseteq \mathbf{SIZE}(n^k)$. His proof combines Shannon's counting lower bound with Karp–Lipton's collapse via an elegant non-constructive case split on whether $\mathbf{NP} \subseteq \mathbf{P/poly}$.

## Proof Architecture

1. **Concrete Tableau Local-Consistency Equivalence (`locallyConsistent_iff_eq_iterStep`, `tableau_circuit_iff_accepts`):**
   - Models a deterministic machine via a local 3-cell transition rule (`LocalMachine Sym m`).
   - Proves constructively (with **zero `Classical.choice`**) that a tableau circuit $D(t, i)$ satisfies $D(0, \cdot) = \mathrm{init}$ and local transition consistency for all $t < T$ **if and only if** $D(t, \cdot) = \mathrm{iterStep}(M.\mathrm{step}, \mathrm{init}, t)$ for all $t \le T$.
   - Deduces **Meyer's Theorem (`meyers_theorem`)**: $\mathbf{EXP} \subseteq \mathbf{P/poly} \implies \mathbf{EXP} = \mathbf{\Sigma_2^p}$ (also with zero `Classical.choice`!).
2. **Lexicographically First Hard Truth Table (`lexFirstHard_exists_unique`):**
   - Proves over finite bitstrings of length $N$ ordered by strict lexicographic order `lexLt` that every nonempty hardness predicate `Hard` admits a **unique** lexicographically smallest hard truth table $T^*$.
3. **Kannan's Theorem (`kannans_theorem`):**
   - **Case 1 ($\mathbf{NP} \subseteq \mathbf{P/poly}$):** Karp–Lipton collapses $\mathbf{\Sigma_4^p} \subseteq \mathbf{\Sigma_2^p}$, so the language $L_k \in \mathbf{\Sigma_4^p} \setminus \mathbf{SIZE}(n^k)$ defined by the lexicographically first hard truth table on $m(n) = \lceil(k+2)\log_2 n\rceil$ bits lies in $\mathbf{\Sigma_2^p} \setminus \mathbf{SIZE}(n^k)$.
   - **Case 2 ($\mathbf{NP} \not\subseteq \mathbf{P/poly}$):** Some $L \in \mathbf{NP} \subseteq \mathbf{\Sigma_2^p}$ lies outside $\mathbf{P/poly}$, hence outside $\mathbf{SIZE}(n^k)$.

## Lean 4 Mapping

| Mathematical Result | Lean 4 Declaration |
|---|---|
| Local consistency $\iff$ exact computation history | `locallyConsistent_iff_eq_iterStep` |
| Tableau circuit acceptance equivalence | `tableau_circuit_iff_accepts` |
| Meyer's Theorem ($\mathbf{EXP} \subseteq \mathbf{P/poly} \implies \mathbf{EXP} = \mathbf{\Sigma_2^p}$) | `meyers_theorem` |
| Unique lexicographically first hard truth table | `lexFirstHard_exists_unique` |
| Kannan's Theorem ($\forall k,\; \mathbf{\Sigma_2^p} \not\subseteq \mathbf{SIZE}(n^k)$) | `kannans_theorem` |
