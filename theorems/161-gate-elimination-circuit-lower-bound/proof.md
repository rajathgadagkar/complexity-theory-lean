# Proof of Theorem 161: Gate-Elimination Circuit Lower Bounds (Schnorr 2n − 2)

## 1. Theorem Statements

1. **Fan-In-2 Wire Bound (`circuit_input_wires_bound`, `circuit_size_ge_sub_one`)**: Every fan-in-2 circuit of $s$ gates whose output depends on all $n \ge 1$ input variables has size $s \ge n - 1$.
2. **General Gate-Elimination Induction (`gate_elimination_induction`)**: If every member of a family $\mathcal{F}_n$ ($n \ge n_0$) admits a variable restriction eliminating at least $k$ gates while remaining in $\mathcal{F}_{n-1}$, then every circuit computing $f \in \mathcal{F}_n$ has size at least $k \cdot (n - n_0)$.
3. **Schnorr's $2n - 2$ Lower Bound (`schnorr_2n_minus_2_lower_bound`)**: Under the standard $2$-gate elimination step for `B₂` circuits, any circuit computing a function in the Schnorr family on $n \ge 1$ variables requires at least $2n - 2$ gates.

## 2. Proof Architecture

- **Wire Counting**: Each fan-in-2 gate introduces $2$ input wires and $1$ internal wire, so a circuit with $s$ gates has at most $s + 1$ distinct external input terminals reachable from the output; if all $n$ variables are essential, $n \le s + 1$, giving $s \ge n - 1$.
- **Inductive Gate Elimination**: Formalizing the restriction-and-simplification invariant on $(n, 	ext{size})$ yields a clean induction proving $k(n - n_0)$ for arbitrary $k$ and instantiating at $k = 2, n_0 = 1$ for Schnorr's $2n - 2$ bound.
