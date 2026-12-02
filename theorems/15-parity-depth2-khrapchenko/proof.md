# Proof Walkthrough & History — Theorem 15: Lower Bounds for Parity (Depth-2 Circuits & Khrapchenko's Formula Bound)

## Historical Context

The Boolean parity function $\mathrm{PARITY}_n(x_1, \dots, x_n) = x_1 \oplus \dots \oplus x_n$ is the canonical benchmark of circuit complexity. Unlike general functions proved hard by Shannon's non-constructive counting argument, $\mathrm{PARITY}_n$ is maximally sensitive: flipping any single input coordinate flips the output.

- **Depth-2 (DNF/CNF) Exponential Lower Bound:** Every DNF or CNF formula computing $\mathrm{PARITY}_n$ must have size at least $2^{n-1}$. This is the base case of the bounded-depth circuit hierarchy that later culminated in Furst–Saxe–Sipser (1984), Ajtai (1983), and Håstad's Switching Lemma (1986) proving $\mathrm{PARITY} \notin \mathbf{AC}^0$.
- **Khrapchenko's Formula Lower Bound (1971):** Valery M. Khrapchenko proved a clean, general lower bound on the leaf count $L(F)$ of any fan-in-2 De Morgan formula computing $f$:
  $$L(F) \ge \frac{|E(A, B)|^2}{|A| \cdot |B|}$$
  for any $A \subseteq f^{-1}(1)$ and $B \subseteq f^{-1}(0)$, where $E(A, B)$ is the set of Hamming-distance-1 pairs between $A$ and $B$. Applied to $\mathrm{PARITY}_n$, this yields the tight quadratic bound $L(F) \ge n^2$ (matched by recursive binary-tree XOR expansions when $n$ is a power of 2).

## Proof Architecture

1. **Sensitivity of Parity (`parity_flip`, `parity_true_count`, `parity_false_count`):**
   - `parity` is defined recursively on `n`, giving an immediate induction for `parity (flip x i) = !(parity x)`.
   - Over the duplicate-free enumeration `allInputs n` of `{0, 1}^n`, `PARITY_n` accepts exactly $2^{n-1}$ inputs and rejects exactly $2^{n-1}$ inputs for all $n \ge 1$.
2. **Depth-2 Lower Bounds (`parity_dnf_size_lower_bound`, `parity_cnf_size_lower_bound`):**
   - Any satisfiable term $t$ in a DNF computing $\mathrm{PARITY}_n$ must mention every variable $i \in \mathrm{Fin}\,n$ (`dnf_term_mentions_all`), otherwise flipping an unmentioned coordinate preserves $t(x) = 1$ while negating $\mathrm{PARITY}_n(x)$.
   - A full term accepts at most one input (`full_term_unique_input`), so mapping each of the $2^{n-1}$ accepting inputs to a witnessing term injects into the DNF, forcing $|d| \ge 2^{n-1}$.
   - Negating a CNF via De Morgan and flipping bit $0$ converts it into an equisized DNF for $\mathrm{PARITY}_n$, yielding $|φ| \ge 2^{n-1}$.
3. **Khrapchenko's Theorem over $\mathbb{N}$ (`khrapchenko_step`, `khrapchenko_bound`):**
   - Avoids division and real numbers by proving $|E(A, B)|^2 \le L(F) \cdot |A| \cdot |B|$ directly in `Nat`.
   - **Leaves (`pos i`, `neg i`):** Every edge $(x, y) \in E(A, B)$ must flip coordinate $i$, so $y = \mathrm{flip}(x, i)$ is unique for each $x \in A$ and $x = \mathrm{flip}(y, i)$ is unique for each $y \in B$, giving $|E(A, B)| \le |A|$ and $|E(A, B)| \le |B|$.
   - **`or F₁ F₂` / `and F₁ F₂`:** Partition $A$ (resp. $B$) by $F_1$ and apply the pure integer Cauchy–Schwarz/AM-GM step `khrapchenko_step`:
     $$e_1^2 \le L_1 a_1 b \;\land\; e_2^2 \le L_2 a_2 b \implies (e_1 + e_2)^2 \le (L_1 + L_2)(a_1 + a_2)b.$$
4. **Quadratic Parity Formula Bound (`parity_formula_size_lower_bound`):**
   - Every $x \in A = \mathrm{PARITY}_n^{-1}(1)$ has $n$ distinct neighbors $\mathrm{flip}(x, i) \in B = \mathrm{PARITY}_n^{-1}(0)$, so $|E(A, B)| \ge n \cdot 2^{n-1}$.
   - Cancelling $(2^{n-1})^2 > 0$ from $(n \cdot 2^{n-1})^2 \le L(F) \cdot 2^{n-1} \cdot 2^{n-1}$ yields $L(F) \ge n^2$.

## Lean 4 Mapping

| Mathematical Result | Lean 4 Declaration |
|---|---|
| Single-bit sensitivity of $\mathrm{PARITY}_n$ | `parity_flip` |
| DNF lower bound $\|d\| \ge 2^{n-1}$ | `parity_dnf_size_lower_bound` |
| CNF lower bound $\|\varphi\| \ge 2^{n-1}$ | `parity_cnf_size_lower_bound` |
| Integer Cauchy–Schwarz step | `khrapchenko_step` |
| Khrapchenko's general formula bound | `khrapchenko_bound` |
| Quadratic parity formula bound $L(F) \ge n^2$ | `parity_formula_size_lower_bound` |
