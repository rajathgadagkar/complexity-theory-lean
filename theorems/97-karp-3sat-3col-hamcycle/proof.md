# Karp's $\mathrm{3SAT} \le_p \mathrm{3COL}$ and $\mathrm{3SAT} \le_p \mathrm{HAMCYCLE}$ Reductions

## Historical Context

In his landmark 1972 paper *"Reducibility among combinatorial problems"*, Richard M. Karp established 21 canonical **$\mathbf{NP}$-complete** problems by polynomial-time many-one reductions from $\mathrm{SAT}$ and $\mathrm{3SAT}$, including **3-Colorability ($\mathrm{3COL}$)** (streamlined via Garey–Johnson–Stockmeyer 1976) and **Directed Hamiltonian Cycle ($\mathrm{HAMCYCLE}$)**.

## Proof Walkthrough

1. **$\mathrm{3SAT} \le_p \mathrm{3COL}$ (`threeSat_iff_threeCol`)**:
   - Given a 3-CNF formula $\varphi$ with $n$ variables and $m$ clauses, we construct the $(3 + 2n + 6m)$-vertex graph $G_{\mathrm{3COL}}(\varphi)$ (`col3Edge φ`) consisting of:
     - A 3-color palette triangle $\{\mathrm{TrueV}, \mathrm{FalseV}, \mathrm{BaseV}\}$;
     - Variable pairs $(x_i, \neg x_i)$ joined to each other and to $\mathrm{BaseV}$, forcing each literal to take color $\mathrm{TrueV}$ or $\mathrm{FalseV}$ consistently;
     - Two chained 3-vertex OR-gadgets per clause $(\ell_1, \ell_2, \ell_3)$ whose output vertex $w_2$ is connected to both $\mathrm{BaseV}$ and $\mathrm{FalseV}$, forcing $w_2 = \mathrm{TrueV}$.
   - `or_gadget_sound` proves that if both inputs to an OR-gadget have color $\mathrm{FalseV}$, its output must also have color $\mathrm{FalseV}$, yielding exact bidirectional equivalence `φ.sat ↔ ∃ c, IsProper3Col φ c`.

2. **$\mathrm{3SAT} \le_p \mathrm{HAMCYCLE}$ (`threeSat_hamCycle_tour_complete`)**:
   - Given $\varphi$ with $n$ variables and $m$ clauses, we construct the directed gadget graph $D_{\mathrm{HAM}}(\varphi)$ (`hamEdge φ`) with $n$ variable rows of length $3m + 2$ and $m$ clause detour vertices.
   - For every satisfying assignment $\alpha$, `mkRowTour` traverses row $i$ left-to-right when $\alpha(i) = \mathrm{true}$ and right-to-left when $\alpha(i) = \mathrm{false}$, taking a detour through each clause vertex $c_j$ witnessed by $\alpha$ and covering every vertex of $D_{\mathrm{HAM}}(\varphi)$.

## Lean 4 Formalization Mapping

- `Lit`, `Clause3`, `ThreeCNF`, `ThreeCNF.sat`: 3-CNF syntax and satisfiability.
- `Col3V`, `col3Edge`, `IsProper3Col`, `or_gadget_sound`, `threeSat_iff_threeCol`: Exact $\mathrm{3SAT} \le_p \mathrm{3COL}$ reduction.
- `HamV`, `hamEdge`, `IsHamCycleList`, `mkRowTour`, `threeSat_hamCycle_tour_complete`: Directed $\mathrm{HAMCYCLE}$ gadget graph and completeness of the assignment-induced tour.
