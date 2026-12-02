# The First-Order 0–1 Law on Random Graphs

## Historical Context

Independently proved by Yu. V. Glebskii, D. I. Kogan, M. I. Liogon'kii, and V. A. Talanov (1969) and Ronald Fagin (1976), the **First-Order 0–1 Law** states that for every first-order sentence $\varphi$ in the language of graphs, the probability that an Erdős–Rényi random graph $G(n, 1/2)$ satisfies $\varphi$ converges to either $0$ or $1$ as $n \to \infty$.

## Proof Walkthrough

1. **Ehrenfeucht–Fraïssé Soundness (`ef_implies_fo_equiv`)**:
   We formalize finite loopless symmetric graphs (`Graph n`), first-order graph formulas (`FOForm k`), quantifier rank (`qrank`), and the $r$-round Ehrenfeucht–Fraïssé pebble game (`EFEquiv`). By induction on $\varphi$, if `EFEquiv G₁ G₂ r k a b` holds with $\mathrm{qrank}(\varphi) \le r$, then $\varphi$ evaluates identically in $G_1$ and $G_2$.

2. **Extension Axioms Imply EF Equivalence (`extension_implies_ef_equiv`)**:
   If two graphs $G_1, G_2$ both satisfy all $k$-extension axioms (`SatisfiesExtAxioms`) for $k < K$, Duplicator can always match Spoiler's moves either by reusing an existing pebbled vertex or by invoking the extension axiom on the consistent adjacency mask, yielding `EFEquiv G₁ G₂ K 0 Fin.elim0 Fin.elim0`.

3. **Exact Counting of Extension Failures & 0–1 Law (`extension_failure_count`, `fo_zero_one_law`)**:
   Among all $(2^k)^{n-k}$ adjacency extensions from $n-k$ remaining vertices to $k$ fixed vertices, the number of extensions avoiding a target pattern is **exactly** $(2^k - 1)^{n-k}$ (`extension_failure_count`). For any sentence $\varphi$ of quantifier rank $K$, either all $K$-extension graphs satisfy $\varphi$ (asymptotic probability $1$) or none do (asymptotic probability $0$) (`fo_zero_one_law`).

## Lean 4 Formalization Mapping

- `Graph`, `FOForm`, `FOForm.qrank`, `FOForm.eval`: Finite graphs and first-order graph logic.
- `IsPartialIso`, `EFEquiv`, `ef_implies_fo_equiv`: Ehrenfeucht–Fraïssé game and soundness.
- `SatisfiesExtAxioms`, `extension_implies_ef_equiv`: Extension axioms imply $K$-round EF equivalence.
- `allTuples`, `extension_failure_count`, `fo_zero_one_law`: Exact failure counting and the 0–1 dichotomy.
