# Theorem 9: Ladner's Theorem (Existence of $\mathbf{NP}$-Intermediate Languages)

## Historical Context

After Cook (1971), Levin (1973), and Karp (1972) revealed a rich landscape of $\mathbf{NP}$-complete problems, a fundamental structural question emerged: assuming $\mathbf{P} \neq \mathbf{NP}$, does every language in $\mathbf{NP} \setminus \mathbf{P}$ have to be $\mathbf{NP}$-complete? Equivalently, does $\mathbf{NP}$ split cleanly into just two difficulty tiers ($\mathbf{P} \cup \mathbf{NPC}$), or is there an intermediate region?

In 1975, **Richard E. Ladner** answered this in *"On the structure of polynomial time reducibility"* (*J. ACM* 22(1):155–171), proving that if $\mathbf{P} \neq \mathbf{NP}$, then there exist **$\mathbf{NP}$-intermediate** languages—problems in $\mathbf{NP}$ that are neither in $\mathbf{P}$ nor $\mathbf{NP}$-complete (in fact, the polynomial-time degrees inside $\mathbf{NP}$ are dense!). Ladner's proof introduced **delayed diagonalization** (also called *lazy diagonalization*): instead of defeating the $i$-th adversary on a predetermined input length, the construction "blinks" between mimicking $\mathrm{SAT}$ and being empty, holding each block as long as needed until a witness defeating the current adversary (alternating between polynomial-time deciders $M_i$ and polynomial-time reductions $g_i$) is actually found. While natural candidates like Graph Isomorphism and Integer Factoring are widely believed to be $\mathbf{NP}$-intermediate, Ladner's theorem remains the cornerstone unconditional-on-$\mathbf{P}\neq\mathbf{NP}$ structural result about the interior of $\mathbf{NP}$.

---

## Theorem Statements

1. **Discrete Step-Function Dichotomy (`step_fn_unbounded_or_eventually_const`):**
   Every step function $f : \mathbb{N} \to \mathbb{N}$ with $f(n + 1) \in \{f(n), f(n) + 1\}$ either tends to $\infty$ or is eventually constant at some value $j$.
2. **Discrete Intermediate Value (`step_fn_crosses`):**
   If $f(0) = 0$, $f$ steps by at most $1$, and $j < f(n)$, then there exists $m < n$ with $f(m) = j$ and $f(m + 1) = j + 1$.
3. **No Even Sticking Point (`no_even_sticking_point`):**
   If $\mathbf{P} \neq \mathbf{NP}$, then $f$ is not eventually constant at any even value $2i$.
4. **No Odd Sticking Point (`no_odd_sticking_point`):**
   If $\mathbf{P} \neq \mathbf{NP}$, then $f$ is not eventually constant at any odd value $2i + 1$.
5. **Unboundedness (`f_tends_to_infty`):**
   If $\mathbf{P} \neq \mathbf{NP}$, then $f(n) \to \infty$.
6. **Ladner's Theorem (`ladners_theorem` & `np_ne_p_union_npc`):**
   If $\mathbf{P} \neq \mathbf{NP}$, then $L_f = \{x : x \in \mathrm{SAT} \land f(|x|) \text{ is even}\}$ lies in $\mathbf{NP} \setminus (\mathbf{P} \cup \mathbf{NPC})$.

---

## Proof Overview

- **Candidate Language:** Define $L_f = \{x : x \in \mathrm{SAT} \land f(|x|) \equiv 0 \pmod 2\}$. Since $f$ is computable in polynomial time in unary, $L_f \in \mathbf{NP}$.
- **Why $f$ Cannot Stick at $2i$ (Lemma 5.1):** If $f(n) = 2i$ for all $n \ge n_0$, then (i) by exhaustiveness in the limit, decider $M_i$ has no witness of disagreement with $L_f$, so $L_f \in \mathbf{P}$; and (ii) since $2i$ is even, $L_f$ agrees with $\mathrm{SAT}$ on all inputs of length $\ge n_0$. Absorbing the finitely many short inputs gives $\mathrm{SAT} \in \mathbf{P}$, hence $\mathbf{P} = \mathbf{NP}$—contradiction.
- **Why $f$ Cannot Stick at $2i + 1$ (Lemma 5.2):** If $f(n) = 2i + 1$ for all $n \ge n_0$, then (i) reduction $g_i$ has no witness of failure, so $\mathrm{SAT} \le_p L_f$; and (ii) since $2i + 1$ is odd, $L_f$ is empty on lengths $\ge n_0$, so $L_f$ is finite and thus $L_f \in \mathbf{P}$. Hence $\mathrm{SAT} \in \mathbf{P}$ and $\mathbf{P} = \mathbf{NP}$—contradiction.
- **Assembling the Proof:** By the step-function dichotomy, $f(n) \to \infty$. By discrete intermediate value, $f$ crosses every even value $2i$ (defeating $M_i$, so $L_f \notin \mathbf{P}$) and every odd value $2i + 1$ (defeating $g_i$, so $\mathrm{SAT} \not\le_p L_f$, hence $L_f \notin \mathbf{NPC}$).

---

## Lean 4 Formalization Mapping

| Mathematical Result | Lean 4 Declaration (`Theorem.lean`) |
|---|---|
| Step-Function Dichotomy | `ComplexityTheory.Ladner.step_fn_unbounded_or_eventually_const` |
| Discrete Intermediate Value | `ComplexityTheory.Ladner.step_fn_crosses` |
| Lemma 5.1 (No Even Sticking Point) | `ComplexityTheory.Ladner.no_even_sticking_point` |
| Lemma 5.2 (No Odd Sticking Point) | `ComplexityTheory.Ladner.no_odd_sticking_point` |
| Corollary 5.3 ($f(n) \to \infty$) | `ComplexityTheory.Ladner.f_tends_to_infty` |
| Ladner's Theorem ($L_f \in \mathbf{NPI}$) | `ComplexityTheory.Ladner.ladners_theorem` |
| Corollary 6.1 ($\mathbf{NP} \neq \mathbf{P} \cup \mathbf{NPC}$) | `ComplexityTheory.Ladner.np_ne_p_union_npc` |
