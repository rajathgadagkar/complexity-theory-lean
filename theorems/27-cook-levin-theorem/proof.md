# The Cook–Levin Theorem ($\mathrm{SAT}$ and $\mathrm{3SAT}$ are $\mathbf{NP}$-Complete)

## Historical Context

In 1971, Stephen A. Cook presented *"The Complexity of Theorem-Proving Procedures"* at STOC, proving that every problem in $\mathbf{NP}$ reduces in polynomial time to Boolean satisfiability ($\mathrm{SAT}$) and 3-CNF satisfiability ($\mathrm{3SAT}$). Independently in the Soviet Union, Leonid A. Levin (1973, *"Universal Sequential Search Problems"*) formulated the same phenomenon in terms of universal *perebor* (brute-force search) problems, establishing tiling and satisfiability as universal search problems.

The Cook–Levin Theorem launched modern computational complexity theory: one year later, Richard Karp (1972) reduced $\mathrm{SAT}$ / $\mathrm{3SAT}$ to 21 foundational combinatorial problems, establishing $\mathbf{NP}$-completeness as the central framework for intractability and giving the $\mathbf{P}$ vs. $\mathbf{NP}$ problem its canonical concrete representative.

## Formalized Statements

All definitions and proofs reside in [`Theorem.lean`](Theorem.lean) under namespace `ComplexityTheory.CookLevin`:

1. **Tseitin Clause-Splitting Reduction ($\mathrm{SAT} \le_p \mathrm{3SAT}$)**:
   - `cnfTo3CNF_is3CNF`: Every clause emitted by `cnfTo3CNF` has length $\le 3$.
   - `cnfTo3CNF_clause_bound`: The number of output clauses is at most $\sum_{c \in \varphi} (|c| + 1)$ (linear blowup).
   - `cnfTo3CNF_equisatisfiable`: Whenever all variables of $\varphi$ are $< V$, $\varphi$ is satisfiable iff `(cnfTo3CNF V φ).1` is satisfiable.
2. **Computation Tableau to Polynomial-Size CNF (`tableauToCNF`)**:
   - `tableauToCNF_vars_lt`: All variables lie in `[0, (T + 1) * W * A)`.
   - `tableauToCNF_size_poly`: The clause count is bounded by
     $$(T + 1) W + (T + 1) W A^2 + W + T W A^4 + 1,$$
     polynomial in $T$, $W$, and $A$.
   - `cook_levin_sat`: For any nondeterministic local-window computation tableau specification `spec : LocalTableauSpec A T W`,
     $$\mathrm{Accepts}(\mathrm{spec}) \iff \mathrm{IsSatisfiable}(\mathrm{tableauToCNF}(\mathrm{spec})).$$
   - `cook_levin_3sat`: Composing `tableauToCNF` with `cnfTo3CNF` yields an explicit 3-CNF formula equisatisfiable with `Accepts spec`.

## Proof Walkthrough

### 1. Clause Splitting (`splitClause` & `cnfTo3CNF`)
Given a clause $\ell_1 \lor \ell_2 \lor \ell_3 \lor \ell_4 \lor R$ of length $\ge 4$, we introduce a fresh variable $z = \mathrm{nextVar}$ and split the clause into $(\ell_1 \lor \ell_2 \lor z)$ and $(\neg z \lor \ell_3 \lor \ell_4 \lor R)$, recursing on the shorter tail. Soundness (`splitClause_sound`) splits on the Boolean value of $a(z)$, while completeness (`splitClause_complete`) sets $z := \neg(\ell_1 \lor \ell_2)$ and extends the assignment on fresh variables $\ge \mathrm{nextVar}$ without disturbing original variables (`evalClause_agree`). Threading `nextVar` across all clauses of $\varphi$ yields `cnfTo3CNF_equisatisfiable`.

### 2. Local-Window Tableau Encoding (`tableauToCNF`)
A bounded nondeterministic Turing machine computation of time $T$ and tape width $W$ over a finite state-and-tape alphabet $\mathrm{Fin}\,A$ is captured by `LocalTableauSpec A T W`: fixed input cells on row $0$ (with unconstrained cells serving as nondeterministic guess bits), a local 3-to-1 transition relation `validWindow a b c d`, boundary padding `pad`, and accepting symbols `isAccepting` on the final row $T$.

Using injective variable indices `cellVar A W t i s = (t * W + i) * A + s`, `tableauToCNF spec` conjoins five clause families:
1. `atLeastOneClauses`: every cell $(t, i)$ holds at least one symbol $s \in \mathrm{Fin}\,A$.
2. `atMostOneClauses`: no cell $(t, i)$ holds two distinct symbols $s_1 < s_2$.
3. `initClauses`: fixed initial cells $(0, i)$ hold `initRow i`.
4. `windowClauses`: for every $(t, i)$ and every invalid 4-tuple $(a, b, c, d)$ compatible with boundary padding, the clause `forbidWindowClause t i a b c d` forbids $(a, b, c, d)$ from occurring simultaneously.
5. `acceptClauses`: a single disjunction asserting that some cell $(T, i)$ holds an accepting symbol.

Completeness (`tableauToCNF_complete`) evaluates `tabToAssign tab` using Euclidean division/modulus inversion (`tabToAssign_cellVar`). Soundness (`tableauToCNF_sound`) extracts the unique symbol per cell via `atLeastOneClauses` and `atMostOneClauses`, then verifies the initial row, every local transition window, and final acceptance. Composing `cook_levin_sat` with `cnfTo3CNF_equisatisfiable` yields `cook_levin_3sat`.
