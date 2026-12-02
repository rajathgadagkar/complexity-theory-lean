# Theorem 3: Vertex Cover–Independent Set Duality and $\mathrm{SAT} \le_p \mathrm{INDSET} / \mathrm{VERTEXCOVER}$

## Historical Context

In 1971, **Stephen Cook** (*"The complexity of theorem-proving procedures"*, *Proc. 3rd ACM STOC*, pp. 151–158) proved that propositional satisfiability ($\mathrm{SAT}$) is **NP-complete** (with **Leonid Levin** independently establishing closely related universal search completeness in 1973). One year later, **Richard Karp** published his transformative 1972 paper *"Reducibility among combinatorial problems"* (*Complexity of Computer Computations*, Plenum, pp. 85–103), showing that **21 classical combinatorial problems** across graph theory, number theory, and logic—including **Clique**, **Vertex Cover**, **Hamiltonian Cycle**, and **Set Cover**—are all NP-complete via polynomial-time many-one ("Karp") reductions from $\mathrm{SAT}$.

Karp's reduction from $\mathrm{SAT}$ to **Independent Set** ($\mathrm{INDSET}$, dual to Clique by graph complementation) and **Vertex Cover** ($\mathrm{VERTEXCOVER}$, dual to Independent Set by vertex-set complementation) established the paradigm of **gadget-based NP-completeness**: encoding each literal occurrence as a vertex, enforcing clause selection via cliques, and enforcing truth-assignment consistency via conflict edges between complementary literals.

---

## Theorem Statements

1. **Vertex Cover–Independent Set Duality (`isVertexCover_iff_compl_isIndependentSet`, `vertexCover_le_iff_independentSet_ge`):**
   For any undirected simple graph $G = (V, E)$ on $N$ vertices and any subset $S \subseteq V$:
   - $S$ is a vertex cover if and only if $V \setminus S$ is an independent set.
   - For $k \le N$, $G$ has a vertex cover of size $\le k$ if and only if $G$ has an independent set of size $\ge N - k$.
2. **Conflict Graph Reduction (`sat_iff_indset`):**
   Given a CNF formula $\varphi$ with $m$ clauses and $N$ total literal occurrences, form the conflict graph $G_\varphi$ on $N$ vertices where distinct vertices $u, v$ are adjacent iff they belong to the same clause or carry complementary literals. Then:
   $$\varphi \text{ is satisfiable} \iff G_\varphi \text{ has an independent set of size } \ge m.$$
3. **Reduction to Vertex Cover (`sat_iff_vertexCover`):**
   Whenever $m \le N$ (e.g., every clause is nonempty):
   $$\varphi \text{ is satisfiable} \iff G_\varphi \text{ has a vertex cover of size } \le N - m.$$

---

## Proof Overview

- **Duality:** An edge $\{u, v\}$ fails to be covered by $S$ precisely when both $u, v \in V \setminus S$. Since $|S| + |V \setminus S| = N$, $|S| \le k \iff |V \setminus S| \ge N - k$.
- **$\mathrm{SAT} \Rightarrow \mathrm{INDSET}$:** Given a satisfying assignment $\alpha$, pick one true literal occurrence $u_j$ per clause $j \in \{1, \dots, m\}$. The chosen vertices belong to distinct clauses and cannot carry complementary literals (since both evaluate to `true` under $\alpha$), forming an independent set of size $m$.
- **$\mathrm{INDSET} \Rightarrow \mathrm{SAT}$:** Let $I$ be an independent set in $G_\varphi$ of size $\ge m$. Because each clause induces a clique in $G_\varphi$, $I$ contains at most one vertex from each of the $m$ clauses. By double-counting over clause fibers, $I$ contains **exactly one** vertex per clause. Defining $\alpha(x) = \mathrm{true}$ iff some vertex in $I$ carries the positive literal $x$ yields a consistent assignment (no complementary pair can both lie in $I$) that satisfies every clause.
- **$\mathrm{SAT} \iff \mathrm{VERTEXCOVER}$:** Follows immediately by composing the independent-set characterization with Vertex Cover–Independent Set duality at $k = N - m$.

---

## Lean 4 Formalization Mapping

| Mathematical Result | Lean 4 Declaration (`Theorem.lean`) |
|---|---|
| Vertex Cover $\iff$ Complement Independent Set | `ComplexityTheory.KarpReductions.isVertexCover_iff_compl_isIndependentSet` |
| Size Duality ($|S| \le k \iff |I| \ge N - k$) | `ComplexityTheory.KarpReductions.vertexCover_le_iff_independentSet_ge` |
| Double-Counting over Clause Fibers | `ComplexityTheory.KarpReductions.card_eq_sum_fibers` |
| $\mathrm{SAT} \iff \mathrm{INDSET}$ (`G_φ`, `m`) | `ComplexityTheory.KarpReductions.sat_iff_indset` |
| $\mathrm{SAT} \iff \mathrm{VERTEXCOVER}$ (`G_φ`, `N - m`) | `ComplexityTheory.KarpReductions.sat_iff_vertexCover` |
