# Theorem 2: Implication Graph Characterization of 2-SAT

## Historical Context

While general propositional satisfiability (SAT) and 3-SAT are NP-complete (Cook 1971, Levin 1973), restricting every clause to at most two literals (**2-SAT**) collapses the complexity dramatically: 2-SAT is solvable in linear time and is **NL-complete**.

The earliest polynomial-time algorithm for 2-SAT was given by **Melven Krom** (1967) using resolution. **Even, Itai, and Shamir** (1976) gave a linear-time backtracking algorithm, and **Bengt Aspvall, Michael F. Plass, and Robert Endre Tarjan** (1979, *"A linear-time algorithm for testing the truth of certain quantified boolean formulas"*, *Information Processing Letters* 8(3):121–123) introduced the celebrated **implication graph characterization**: a 2-CNF formula $\varphi$ is satisfiable if and only if no variable $x_i$ lies in the same strongly connected component as its negation $\neg x_i$. Combining this graph characterization with directed reachability ($\mathrm{STCON} \in \mathbf{NL}$) immediately places $\mathrm{2UNSAT} \in \mathbf{NL}$, and hence by Immerman–Szelepcsényi ($\mathbf{NL} = \mathbf{coNL}$), $\mathrm{2SAT} \in \mathbf{NL} \subseteq \mathbf{P}$.

---

## Theorem Statement

Let $\varphi$ be a 2-CNF formula over variables $x_1, \dots, x_n$. The **implication graph** $G_\varphi$ has $2n$ vertices $\{x_i, \neg x_i : i \in \mathrm{Fin}\,n\}$, and each clause $(\ell \lor m) \in \varphi$ contributes the two directed edges $\neg \ell \to m$ and $\neg m \to \ell$. Write $u \leadsto v$ if there is a directed path (possibly of length $0$) from $u$ to $v$ in $G_\varphi$.

1. **Contrapositive Symmetry (`reach_contrapositive`):** For all literals $u, v$, $u \leadsto v \implies \neg v \leadsto \neg u$.
2. **Unsatisfiability Criterion (`cycle_implies_unsat`):** If there exists $i$ with $x_i \leadsto \neg x_i$ and $\neg x_i \leadsto x_i$, then $\varphi$ is unsatisfiable.
3. **Satisfiability Converse (`no_cycle_implies_sat`):** If there is no $i$ with both $x_i \leadsto \neg x_i$ and $\neg x_i \leadsto x_i$, then $\varphi$ is satisfiable.
4. **Full Characterization (`two_sat_iff_no_contradictory_cycle`):**
   $$\varphi \text{ is satisfiable} \iff \forall i,\; \neg(x_i \leadsto \neg x_i \land \neg x_i \leadsto x_i).$$

---

## Proof Overview

- **Contrapositive Symmetry:** Every single edge $\neg \ell \to m$ from clause $(\ell \lor m)$ has a paired contrapositive edge $\neg m \to \ell$. Reversing a path edge-by-edge by induction yields $\neg v \leadsto \neg u$.
- **Soundness ($\Rightarrow$):** Under any satisfying assignment $\alpha$, an edge $u \to v$ enforces $\alpha(u) = \mathrm{true} \implies \alpha(v) = \mathrm{true}$. By induction along paths, $u \leadsto v$ preserves truth. If $x_i \leadsto \neg x_i$ and $\neg x_i \leadsto x_i$, then both $\alpha(x_i) = \mathrm{true}$ and $\alpha(x_i) = \mathrm{false}$ yield immediate contradictions.
- **Constructive Greedy Closure ($\Leftarrow$):** Maintain a partial assignment $P : \mathrm{Fin}\,n \to \mathrm{Option}\,\mathrm{Bool}$ satisfying the **closure invariant**: whenever $u$ is assigned `true` by $P$ and $u \leadsto v$, $v$ is also assigned `true` by $P$.
  - Start from the empty assignment $P_0 \equiv \mathrm{none}$ (vacuously closed).
  - While some variable $x$ is unassigned, by hypothesis at least one literal $\ell \in \{x, \neg x\}$ satisfies $\neg(\ell \leadsto \neg \ell)$.
  - Assign `true` to every literal reachable from $\ell$ (and `false` to their negations). Contrapositive symmetry guarantees two invariants: (i) $\ell$ cannot reach both $m$ and $\neg m$ (else $\ell \leadsto m \leadsto \neg \ell$), and (ii) $\ell$ cannot reach any literal already assigned `false` by $P$ (else by contrapositive and closure of $P$, $\neg \ell$ would already be assigned `true`, contradicting that $x$ was unassigned).
  - Thus the extended assignment $P'$ preserves closure and strictly decreases the number of unassigned variables. Strong induction terminates at a total closed assignment $\alpha$, which satisfies every clause $(\ell \lor m)$ because $\neg \ell \to m$ forces $\alpha(m) = \mathrm{true}$ whenever $\alpha(\ell) = \mathrm{false}$.

---

## Lean 4 Formalization Mapping

| Mathematical Result | Lean 4 Declaration (`Theorem.lean`) |
|---|---|
| Contrapositive Symmetry | `ComplexityTheory.TwoSAT.reach_contrapositive` |
| Contradictory Cycle $\Rightarrow$ UNSAT | `ComplexityTheory.TwoSAT.cycle_implies_unsat` |
| Greedy Closure Invariant Preservation | `ComplexityTheory.TwoSAT.extendPartial_spec` |
| No Contradictory Cycle $\Rightarrow$ SAT | `ComplexityTheory.TwoSAT.no_cycle_implies_sat` |
| Full 2-SAT Characterization | `ComplexityTheory.TwoSAT.two_sat_iff_no_contradictory_cycle` |
