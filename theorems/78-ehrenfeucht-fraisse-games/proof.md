# Ehrenfeucht–Fraïssé Games & $\mathrm{EVEN} \notin \mathbf{FO}$

## Historical Context

In 1954, **Roland Fraïssé** characterized elementary equivalence of relational structures via back-and-forth families of partial isomorphisms, and in 1961 **Andrzej Ehrenfeucht** reformulated this characterization as a finite two-player pebble game (Spoiler vs. Duplicator). Ehrenfeucht–Fraïssé (EF) games are the primary lower-bound method in finite model theory and descriptive complexity, famously showing that parity ($\mathrm{EVEN}$) and connectivity are not first-order definable.

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.EhrenfeuchtFraisse`), we formalize first-order logic over finite linear orders (`FOForm`, `qrank`, `eval`) and the $k$-round EF game (`PartialIso`, `EFEquiv`), and prove:

1. **Ehrenfeucht–Fraïssé Soundness Theorem (`ef_implies_fo_equiv`)**:
   If Duplicator has a $k$-round winning strategy from pebble configuration `(xs, ys)` (`EFEquiv A B k xs ys`), then for every `FOForm` $\varphi$ with $\varphi.\mathrm{qrank} \le k$,
   $$\varphi.\mathrm{eval}\,A\,xs = \varphi.\mathrm{eval}\,B\,ys.$$

2. **Linear-Order EF Strategy (`closeK_implies_efEquiv`)**:
   For any $k \in \mathbb{N}$ and linear orders of sizes $A, B \ge 2^k$, Duplicator has a $k$-round winning strategy from the empty configuration: `EFEquiv A B k [] []`.

3. **Inexpressibility of Parity (`even_not_fo_definable`)**:
   No first-order sentence $\varphi : \mathrm{FOForm}$ can satisfy $\varphi.\mathrm{eval}\,n\,[] = \mathrm{true} \iff n \equiv 0 \pmod{2}$ for all $n \in \mathbb{N}$.

## Proof Structure

1. **Game-to-Logic Induction**: `ef_implies_fo_equiv` proceeds by structural induction on $\varphi$, using `PartialIso` at atomic formulas (`eq`, `lt`) and the back-and-forth clauses of `EFEquiv` at quantifiers (`ex`, `all`).
2. **Distance-Preserving Invariant**: `CloseK A B k xs ys` maintains exact equality of distances $< T(k) = 2^k - 1$ to the endpoints $0$ and $n-1$, and exact equality of interior pebble gaps $< 2^k$.
3. **Parity Separation**: Taking $k = \varphi.\mathrm{qrank}$, $A = 2^{k+1}$ (even), and $B = 2^{k+1} + 1$ (odd) gives `EFEquiv A B k [] []`, forcing $\varphi.\mathrm{eval}\,A\,[] = \varphi.\mathrm{eval}\,B\,[]$, a contradiction.

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms**.
- Verified with `lean theorems/78-ehrenfeucht-fraisse-games/Theorem.lean` (exit code 0, zero warnings).
