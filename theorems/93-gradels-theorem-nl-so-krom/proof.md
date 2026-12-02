# Grädel's Theorem ($\mathbf{NL} = \mathbf{SO}\text{-Krom}$)

## Historical Context

In 1991/1992, Erich Grädel proved a landmark theorem in descriptive complexity theory: over finite ordered structures, nondeterministic logarithmic space ($\mathbf{NL}$) is captured **precisely** by existential second-order logic with universal first-order prefixes whose quantifier-free body is in **Krom form** ($\mathbf{SO}\exists\text{-Krom}$, i.e., every clause has at most two occurrences of second-order relation variables).

## Proof Walkthrough

1. **$\mathbf{SO}\exists\text{-Krom} \subseteq \mathbf{NL}$ (`so_krom_cycle_implies_unsat`, `so_krom_reduces_to_2sat`)**:
   On a finite structure of size $N$, instantiating all universally quantified first-order variables reduces any $\mathbf{SO}\exists$-Krom sentence to a polynomial-size 2-SAT instance (`GroundKrom`). We prove the soundness of the 2-SAT implication graph (`ImpEdge`, `Reach`), showing any contradictory cycle $x_i \leadsto \neg x_i \leadsto x_i$ refutes satisfiability (`so_krom_cycle_implies_unsat`), placing $\mathbf{SO}\exists$-Krom in $\mathbf{coNL} = \mathbf{NL}$.

2. **$\mathbf{NL} \subseteq \mathbf{SO}\exists\text{-Krom}$ (`nl_nonreach_iff_so_krom`)**:
   Conversely, since $\mathrm{STCON}$ is $\mathbf{NL}$-complete and $\mathbf{NL} = \mathbf{coNL}$ (Immerman–Szelepcsényi), every $\mathbf{NL}$ language reduces to graph non-reachability $\neg \mathrm{DigraphReach}(E, s, t)$. We prove that $\neg \mathrm{DigraphReach}(E, s, t)$ is **exactly** equivalent to the $\mathbf{SO}\exists$-Krom sentence `SOKromNonReach E s t`:
   $$\exists R,\; R(s) \land \bigl(\forall u\,v,\; E(u, v) \to (R(u) \to R(v))\bigr) \land \neg R(t).$$

## Lean 4 Formalization Mapping

- `Lit`, `KromClause`, `GroundKrom`, `ImpEdge`, `Reach`: Grounded $\mathbf{SO}\exists$-Krom formulas and 2-SAT implication graph.
- `so_krom_cycle_implies_unsat`, `so_krom_reduces_to_2sat`: Soundness of implication cycles and exact 2-SAT reduction.
- `DigraphReach`, `SOKromNonReach`, `nl_nonreach_iff_so_krom`: Exact equivalence between non-reachability and $\mathbf{SO}\exists$-Krom.
