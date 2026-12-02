# Theorem 7: The Deterministic Time Hierarchy Theorem and $\mathbf{P} \subsetneq \mathbf{EXP}$

## Historical Context

In 1965, **Juris Hartmanis and Richard E. Stearns** published *"On the computational complexity of algorithms"* (*Transactions of the American Mathematical Society* 117:285–306), founding computational complexity theory as a mathematical discipline and earning the 1993 Turing Award. In that paper, they proved the first **Time Hierarchy Theorem**: given strictly more time (subject to time-constructibility), a deterministic Turing machine can decide strictly more languages.

One year later, **F. C. Hennie and Richard E. Stearns** (1966, *"Two-tape simulation of multitape Turing machines"*, *J. ACM* 13(4):533–546) showed that any $k$-tape Turing machine running in time $T(n)$ can be simulated by a fixed universal two-work-tape machine in time $O(T(n)\log T(n))$, sharpening the separation hypothesis to the celebrated condition
$$f(n)\log f(n) = o(g(n)) \implies \mathbf{DTIME}(f(n)) \subsetneq \mathbf{DTIME}(g(n)).$$
This immediately yields the strict polynomial hierarchy of deterministic time classes $\mathbf{DTIME}(n^a) \subsetneq \mathbf{DTIME}(n^b)$ ($1 \le a < b$) and the landmark unconditional separation **$\mathbf{P} \subsetneq \mathbf{EXP}$**. As Allan Borodin's 1972 Gap Theorem later demonstrated, the time-constructibility hypothesis is genuinely indispensable: without it, arbitrary computable time bounds can collapse across exponential gaps.

---

## Theorem Statements

1. **Asymptotic Separation Bounds (proved from first principles over `Nat`):**
   - `pow_le_two_pow`: $\forall c,\; \exists N,\; \forall n \ge N,\; n^c \le 2^n$.
   - `poly_log_littleO`: For $a < b$, $n^a (\log_2(n^a) + 1) = o(n^b)$.
   - `exp_log_littleO`: $2^n (\log_2(2^n) + 1) = o(2^{2n})$.
2. **Deterministic Time Hierarchy Theorem (`time_hierarchy`):**
   If $g$ is time-constructible and $f(n)(\log_2(f(n)) + 1) = o(g(n))$, then
   $$\mathbf{DTIME}(f(n)) \subsetneq \mathbf{DTIME}(g(n)).$$
3. **Corollaries:**
   - `dtime_poly_hierarchy`: $\mathbf{DTIME}(n^a) \subsetneq \mathbf{DTIME}(n^b)$ for $a < b$.
   - `p_strict_subset_exp`: **$\mathbf{P} \subsetneq \mathbf{EXP}$**.

---

## Proof Overview

- **Diagonal Language $D \in \mathbf{DTIME}(g)$:** On input $x$, the clocked diagonal machine $m_D$ simulates $M_x(x)$ via the efficient universal machine $U$ for up to $g(|x|)$ steps; if the simulation halts with output $b$, $m_D$ outputs $\neg b$, and otherwise outputs `false`. Because $g$ is time-constructible, $m_D$ runs in $O(g(n))$ time.
- **Contradiction ($D \notin \mathbf{DTIME}(f)$):** Suppose some machine $m$ decides $D$ in time $c \cdot f(n)$. Under $U$, simulating $m$ for $t \le c f(n)$ steps takes at most
  $$C_m \cdot t \cdot (\log_2 t + 1) \;\le\; \bigl(C_m c (\log_2 c + 2)\bigr) \cdot f(n)(\log_2(f(n)) + 1).$$
  Because $f(n)(\log_2(f(n)) + 1) = o(g(n))$, there is a threshold $N$ past which this bound is $\le g(n)$. Picking a padded encoding $\alpha$ of $m$ with $|\alpha| \ge N$, $m_D$ completes the simulation on $\alpha$ and flips $m$'s output, contradicting that $m$ decides $D$.
- **$\mathbf{P} \subsetneq \mathbf{EXP}$:** Since $n^c \le 2^n$ for all large $n$, $\mathbf{P} \subseteq \mathbf{DTIME}(2^n)$. Applying the hierarchy theorem to $2^n$ vs. $2^{2n}$ gives $\mathbf{DTIME}(2^n) \subsetneq \mathbf{DTIME}(2^{2n}) \subseteq \mathbf{DTIME}(2^{n^2}) \subseteq \mathbf{EXP}$.

---

## Lean 4 Formalization Mapping

| Mathematical Result | Lean 4 Declaration (`Theorem.lean`) |
|---|---|
| $n^c \le 2^n$ eventually | `ComplexityTheory.TimeHierarchy.pow_le_two_pow` |
| $n^a (\log_2 n^a + 1) = o(n^b)$ ($a < b$) | `ComplexityTheory.TimeHierarchy.poly_log_littleO` |
| $2^n (\log_2 2^n + 1) = o(2^{2n})$ | `ComplexityTheory.TimeHierarchy.exp_log_littleO` |
| Deterministic Time Hierarchy Theorem | `ComplexityTheory.TimeHierarchy.time_hierarchy` |
| $\mathbf{DTIME}(n^a) \subsetneq \mathbf{DTIME}(n^b)$ | `ComplexityTheory.TimeHierarchy.dtime_poly_hierarchy` |
| $\mathbf{P} \subsetneq \mathbf{EXP}$ | `ComplexityTheory.TimeHierarchy.p_strict_subset_exp` |
