# Theorem 12: Weak Karp–Lipton Theorem (Decision-to-Search Self-Reduction for $\mathrm{SAT}$)

## Historical Context

In 1980, **Richard M. Karp and Richard J. Lipton** published *"Some connections between nonuniform and uniform complexity classes"* (*Proc. 12th ACM STOC*, pp. 302–309), investigating what would happen if $\mathbf{NP}$ had polynomial-size Boolean circuits ($\mathbf{NP} \subseteq \mathbf{P/poly}$). Because circuit families are non-uniform (no algorithm need compute $C_n$ from $n$), $\mathbf{NP} \subseteq \mathbf{P/poly}$ is not known to imply $\mathbf{P} = \mathbf{NP}$. Nevertheless, Karp and Lipton proved that it collapses the entire Polynomial Hierarchy to its second level ($\mathbf{PH} = \mathbf{\Sigma_2^p}$).

The first major step of their proof—known as the **Weak Karp–Lipton Theorem**—shows that if $\mathrm{SAT}$ has polynomial-size *decision* circuits $\{C_n\}$, then $\mathrm{SAT}$ also has polynomial-size *search* circuits $\{D_n\}$ that actually output a satisfying assignment whenever one exists. The mechanism is **downward self-reducibility**: fixing variables $x_1, \dots, x_n$ one at a time by querying $C_n(\psi[x_i := 0])$ requires only $n$ copies of $C_n$ (so $|D_n| = O(n \cdot |C_n|)$) and, moreover, always returns the **lexicographically smallest** satisfying assignment!

---

## Theorem Statements

1. **Substitution Lemma (`Formula.eval_subst`):**
   For any propositional formula $\varphi$ over $\mathrm{Fin}\,n$, variable $i$, constant $b \in \mathrm{Bool}$, and assignment $\alpha$,
   $$(\varphi[x_i := b])(\alpha) = \varphi(\mathrm{update}\,\alpha\,i\,b).$$
2. **Weak Karp–Lipton Correctness (`weak_karp_lipton_correct`):**
   Given any sound and complete $\mathrm{SAT}$ decision oracle `decideSAT : Formula n → Bool` (modeling $C_n$), the explicit $n$-query greedy self-reduction `findAssignment decideSAT φ` outputs a **satisfying assignment** of $\varphi$ whenever $\varphi$ is satisfiable.
3. **Lexicographic Minimality (`weak_karp_lipton_lex_min`):**
   For any satisfiable $\varphi$ and any satisfying assignment $\gamma$ of $\varphi$, on the first coordinate $j \in \mathrm{Fin}\,n$ where `findAssignment decideSAT φ` and $\gamma$ disagree, `findAssignment decideSAT φ` assigns `false` and $\gamma$ assigns `true`.

---

## Proof Overview

We maintain the loop invariant (`selfReduceAux_inv`) across stages $k = 0, 1, \dots, n$:
1. The working formula $\psi_k$ equals $\varphi$ with its first $k$ variables substituted by the partial assignment $\alpha_k$ (`substPrefix φ α_k k`).
2. $\psi_k$ remains satisfiable: if `decideSAT (ψ_k[x_k := false]) = true`, we set $b_k = \mathrm{false}$ and $\psi_{k+1} = \psi_k[x_k := \mathrm{false}]$ is satisfiable; otherwise $\psi_k[x_k := \mathrm{false}]$ is unsatisfiable, so by `satisfiable_subst_dichotomy`, $\psi_{k+1} = \psi_k[x_k := \mathrm{true}]$ must be satisfiable!
3. Lexicographic minimality: whenever $\alpha_{k+1}(j) = \mathrm{true}$ and $\gamma$ agrees with $\alpha_{k+1}$ on $< j$, $\gamma(j)$ cannot be `false`—otherwise $\gamma$ would witness satisfiability of $\psi_j[x_j := \mathrm{false}]$, contradicting that the oracle returned `false`.

At $k = n$, all $n$ variables have been fixed, so `eval_substPrefix` gives $\varphi(\alpha_n) = \psi_n(\beta) = \mathrm{true}$.

---

## Lean 4 Formalization Mapping

| Mathematical Result | Lean 4 Declaration (`Theorem.lean`) |
|---|---|
| Substitution Lemma | `ComplexityTheory.WeakKarpLipton.Formula.eval_subst` |
| Self-Reduction Dichotomy | `ComplexityTheory.WeakKarpLipton.satisfiable_subst_dichotomy` |
| Weak Karp–Lipton Correctness | `ComplexityTheory.WeakKarpLipton.weak_karp_lipton_correct` |
| Lexicographic Minimality | `ComplexityTheory.WeakKarpLipton.weak_karp_lipton_lex_min` |
