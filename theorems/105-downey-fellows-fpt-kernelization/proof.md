# Downey–Fellows Parameterized Complexity: $\mathbf{FPT} \iff$ Kernelization & Buss's $O(k^2)$ Kernel

## Historical Context

Rodney Downey and Michael Fellows (1995) founded parameterized complexity theory, and Cai, Chen, Downey, and Fellows (1997) proved that a decidable nontrivial parameterized problem is **Fixed-Parameter Tractable ($\mathbf{FPT}$)** if and only if it admits a **kernelization** whose reduced instance size is bounded solely by a function $g(k)$ of the parameter. Sam Buss's classic $O(k^2)$ kernel for **$k$-Vertex Cover** is the canonical example.

## Proof Walkthrough

1. **$\mathbf{FPT} \iff$ Kernelization (`fpt_implies_kernel`, `kernel_implies_fpt`)**:
   - **Forward ($\mathbf{FPT} \implies \mathrm{Kernel}$)**: Given an FPT decider running in time $f(k) \cdot (|x|+1)^c$, if $f(k) \le |x|$ we run the decider in polynomial time $|x|(|x|+1)^c$ and emit a constant YES/NO witness (`yes₀`/`no₀`); otherwise $|x| < f(k)$ and $x$ is already a kernel bounded by $f(k)$.
   - **Converse ($\mathrm{Kernel} \implies \mathbf{FPT}$)**: Applying any decidable brute-force solver to the kernel `K.kern x` of size $\le g(k)$ yields total runtime $T_{\mathrm{bf}}(g(k))$, which is FPT.

2. **Buss's $O(k^2)$ Kernel for $k$-Vertex Cover (`buss_high_degree_forced`, `buss_edge_bound`)**:
   - **High-degree rule**: If a vertex $v$ has degree $> k$ in a simple graph, then omitting $v$ from a vertex cover $S$ forces all $> k$ distinct neighbors of $v$ into $S$, contradicting $|S| \le k$.
   - **Quadratic edge bound**: Once every vertex has degree $\le k$, any vertex cover $S$ of size $\le k$ can cover at most $\sum_{v \in S} \deg(v) \le k^2$ edges, so any instance with $> k^2$ edges is a NO-instance.

## Lean 4 Formalization Mapping

- `ParamProblem`, `IsFPT`, `HasKernel`, `fpt_implies_kernel`, `kernel_implies_fpt`.
- `Edge`, `IsVertexCover`, `incidentEdges`, `deg`, `buss_high_degree_forced`, `buss_edge_bound`.
