# Theorem 4: Savitch's Midpoint Reachability Recursion and $\mathbf{PSPACE} = \mathbf{NPSPACE}$

## Historical Context

In 1970, **Walter J. Savitch** published *"Relationships between nondeterministic and deterministic tape complexities"* (*Journal of Computer and System Sciences* 4(2):177–192), proving one of the most startling collapses in all of complexity theory: for every space bound $s(n) \ge \log n$,
$$\mathbf{NSPACE}(s(n)) \subseteq \mathbf{DSPACE}(s(n)^2),$$
and consequently **$\mathbf{PSPACE} = \mathbf{NPSPACE}$**.

Unlike time—where the best known deterministic simulation of $\mathbf{NTIME}(T)$ incurs an exponential blowup $2^{O(T)}$ and $\mathbf{P}$ vs. $\mathbf{NP}$ remains open—**memory is reusable**. Savitch's breakthrough was to replace step-by-step guessing in the configuration graph with **divide-and-conquer midpoint recursion**: testing whether $v$ is reachable from $u$ in at most $2^i$ steps by guessing a midpoint $w$ and recursively checking both halves of length $\le 2^{i-1}$, **reusing the exact same work-tape stack frame** for the second recursive call after the first returns. Although the running time blows up to $n^{O(\log n)}$, the space grows only quadratically ($O(s(n)^2)$). Whether the quadratic blowup can be eliminated—for example, whether $\mathbf{L} = \mathbf{NL}$—remains a central open problem over fifty years later.

---

## Theorem Statements

1. **Base Case (`reachPow_zero_iff`):** $\mathrm{Reach}(u, v, 0) \iff u = v \lor (u, v) \in E$.
2. **Midpoint Recursion (`reachPow_succ_iff`):** For all $i \ge 0$,
   $$\mathrm{Reach}(u, v, i + 1) \iff \exists w \in \mathrm{Fin}\,n,\; \mathrm{Reach}(u, w, i) \land \mathrm{Reach}(w, v, i).$$
3. **Simple-Path Shortening via Pigeonhole (`reachable_iff_reachWithin_pred`):** In any $n$-vertex directed graph, $t$ is reachable from $s$ if and only if $t$ is reachable from $s$ by a path of length at most $n - 1$.
4. **Logarithmic Depth Completeness (`reachable_iff_reachPow`):** Whenever $n \le 2^i$ (e.g., $i = \lceil \log_2 n \rceil$), $\mathrm{Reachable}(s, t) \iff \mathrm{Reach}(s, t, i)$.
5. **Correctness of Savitch's Recursive Algorithm (`savitchRec_iff_reachPow`):** The executable boolean recursion `savitchRec adj u v i` returns `true` iff $\mathrm{Reach}(u, v, i)$ holds.
6. **Collapse of Polynomial Space (`pspace_eq_npspace`):** From $\mathbf{DSPACE}(s) \subseteq \mathbf{NSPACE}(s)$ and Savitch's inclusion $\mathbf{NSPACE}(s) \subseteq \mathbf{DSPACE}(s^2)$ for $s(n) \ge \log n$, it follows that $\mathbf{PSPACE} = \mathbf{NPSPACE}$.

---

## Proof Overview

- **Midpoint Splitting:** A walk of length $k \le 2^{i+1}$ splits at step $k_1 = \lfloor k / 2 \rfloor \le 2^i$ into two walks of lengths $k_1 \le 2^i$ and $k - k_1 \le 2^i$ meeting at some midpoint vertex $w$. Conversely, concatenating two walks of length $\le 2^i$ gives a walk of length $\le 2^{i+1}$.
- **Pigeonhole Shortening:** Any walk of length $k \ge n$ visits $k + 1 \ge n + 1$ vertices in $\mathrm{Fin}\,n$. By the finite pigeonhole principle (`pigeonhole`), two indices $i < j \le n$ visit the same vertex; excising the sub-walk between $i$ and $j$ yields a strictly shorter walk (`shorten_walk`). Strong induction on $k$ reduces any walk to length $\le n - 1 < 2^{\lceil \log_2 n \rceil}$.
- **Polynomial Closure:** If $L \in \mathbf{NSPACE}(n^c)$ ($c \ge 1$), then since $\log_2 n \le n^c$ (`log2_le_pow`), Savitch's theorem places $L \in \mathbf{DSPACE}((n^c)^2) = \mathbf{DSPACE}(n^{2c}) \subseteq \mathbf{PSPACE}$.

---

## Lean 4 Formalization Mapping

| Mathematical Result | Lean 4 Declaration (`Theorem.lean`) |
|---|---|
| Base Case `Reach(u, v, 0)` | `ComplexityTheory.Savitch.reachPow_zero_iff` |
| Midpoint Recursion `Reach(u, v, i+1)` | `ComplexityTheory.Savitch.reachPow_succ_iff` |
| Finite Pigeonhole Principle | `ComplexityTheory.Savitch.pigeonhole` |
| Simple-Path Bound ($k < n$) | `ComplexityTheory.Savitch.reachable_iff_reachWithin_pred` |
| Completeness at Depth $\lceil \log_2 n \rceil$ | `ComplexityTheory.Savitch.reachable_iff_reachPow` |
| Savitch Algorithm Correctness | `ComplexityTheory.Savitch.savitchRec_iff_reachPow` |
| $\mathbf{PSPACE} = \mathbf{NPSPACE}$ | `ComplexityTheory.Savitch.pspace_eq_npspace` |
