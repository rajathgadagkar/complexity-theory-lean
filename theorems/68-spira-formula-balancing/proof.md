# Spira's Formula Depth Balancing Theorem

## Historical Context

In 1971, **Philip M. Spira** proved in *"On Time-Hardware Complexity Tradeoffs for Boolean Functions"* (Proceedings of the 4th Hawaii International Symposium on System Sciences, 525–527) that every Boolean formula $F$ of leaf-size $L$ — no matter how deeply skewed — can be transformed into an **equivalent** De Morgan formula $F'$ of depth $O(\log L)$. This foundational result establishes that polynomial-size Boolean formulas characterize $\mathbf{NC}^1$.

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.SpiraBalancing`), we formalize Spira's complete recursive tree-separator algorithm and correctness proof constructively (zero `Classical.choice`):

1. **1-Hole Contexts & Multiplexer Decomposition (`ctx_eval_mux`, `muxFormula_eval`, `muxFormula_depth`)**:
   For any 1-hole De Morgan formula context `C` and subformula `G`:
   `(C.fill G).eval x = if G.eval x then (C.fill (.const true)).eval x else (C.fill (.const false)).eval x`,
   realized as `muxFormula G CT CF = (G ∧ CT) ∨ (¬G ∧ CF)` with depth at most `3 + max G.depth (max CT.depth CF.depth)`.

2. **Heavy-Subtree Separator (`findSep`, `findSep_fill`, `findSep_bounds`)**:
   Walking down the heavier child at each binary gate until `G.size ≤ limit` yields `(C, G) = findSep limit F` with `C.fill G = F`, `G.size ≤ limit`, and `limit + 1 ≤ 2 * G.size`.

3. **Spira's $O(\log L)$ Depth Balancing (`spira_depth_balancing`)**:
   With the exponential capacity sequence `spiraCap 0 = 2`, `spiraCap (k + 1) = (3 * spiraCap k) / 2` ($\approx 2 (3/2)^k$), every formula $F$ with `F.size ≤ spiraCap k` has an equivalent De Morgan formula $F'$ of depth at most $3k + 2$.

## Proof Structure

1. **Base Case ($k = 0$, `base_size_le_two`)**: Using De Morgan negation pushdown (`Formula.negate`), any formula of size $\le 2$ (even with arbitrarily deep chains of unary `not` gates) is simplified to an equivalent formula of depth $\le 2$ (and depth $\le 1$ when size $= 1$).
2. **Inductive Step ($k + 1$)**: If `F.size > spiraCap k`, running `findSep (spiraCap k) F` yields `G` and `C` such that `G.size ≤ spiraCap k` and `(C.fill (.const b)).size ≤ spiraCap k` (via `spiraCap k + 1 ≤ 2 * G.size` and `F.size ≤ (3 * spiraCap k) / 2`). Balancing `G`, `C.fill (.const true)`, and `C.fill (.const false)` inductively and combining via `muxFormula` increases depth by at most $3$, giving depth $\le 3(k + 1) + 2$.

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms** (and zero `Classical.choice`).
- Verified with `lean theorems/68-spira-formula-balancing/Theorem.lean` (exit code 0, zero warnings).
