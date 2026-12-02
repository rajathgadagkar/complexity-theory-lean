# Tseitin Resolution Width Lower Bound

## Historical Context

In 1968, Grigori S. Tseitin introduced unsatisfiable XOR-constraint formulas defined over graphs $G = (V, E)$ with odd total vertex charge. Alasdair Urquhart (1987) proved the first exponential Resolution size lower bounds for Tseitin formulas on expander graphs, and Eli Ben-Sasson and Avi Wigderson (1999/2001) distilled the proof into an elementary **clause-width** lower bound via subadditive vertex-set complexity measures.

## Proof Walkthrough

1. **Graph Parity & Unsatisfiability (`xor_fold_vertexParity`, `tseitin_unsat`)**:
   Because every edge $e \in E$ is incident to exactly two distinct endpoints $u(e) \neq v(e)$, XOR-summing the edge-incidence parities across all vertices cancels every edge variable modulo $2$ (`xor_fold_vertexParity`). Consequently, if $\bigoplus_{w \in V} \chi(w) = \mathrm{true}$, no edge assignment can satisfy all vertex parity equations (`tseitin_unsat`).

2. **Connected Subgraph Satisfiability (`tseitin_proper_subset_sat`)**:
   If $G$ is connected and $S \subsetneq V$ is a proper subset with $v_0 \notin S$, toggling all edges along a path from any unsatisfied vertex $w \in S$ to $v_0$ flips the parity at $w$ and $v_0$ while preserving the parity of every intermediate vertex (`vertexParity_flipPath`). Iterating over all vertices in $S$ produces an edge assignment satisfying all equations in $S$.

3. **BSW Complexity Measure & Width Lower Bound (`bsw_exists_mid_clause`, `tseitin_width_lower_bound`)**:
   Define $\mu(C) \le k$ (`HasMeasureLe G C k`) to mean some subset $S \subseteq V$ of size $\le k$ entails $C$. Every axiom clause has $\mu \le 1$, $\mu$ is subadditive under resolution (`subsetSize_union_le`), and by `tseitin_proper_subset_sat` the empty clause $\bot$ cannot be entailed by any proper subset, so $\mu(\bot) > 2\lfloor V/3 \rfloor$. By tree splitting (`bsw_exists_mid_clause`), every Resolution refutation contains a clause $C^*$ with $\lfloor V/3 \rfloor < \mu(C^*) \le 2\lfloor V/3 \rfloor$, forcing proof width $\ge \mathrm{expansion}(G)$.

## Lean 4 Formalization Mapping

- `TseitinGraph`, `xor_fold_vertexParity`, `tseitin_unsat`: Handshaking-mod-2 cancellation and unsatisfiability.
- `EdgePath`, `flipPath`, `vertexParity_flipPath`, `tseitin_proper_subset_sat`: Path-flipping satisfiability on proper subsets.
- `ResProof`, `HasMeasureLe`, `bsw_exists_mid_clause`, `tseitin_width_lower_bound`: BSW subadditive measure splitting and width lower bound.
