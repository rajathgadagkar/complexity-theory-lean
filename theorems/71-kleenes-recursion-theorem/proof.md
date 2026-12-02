# Kleene's Recursion Theorem (Fixed-Point Theorem, Quines & Rice's Theorem)

## Historical Context

In 1938, **Stephen Cole Kleene** proved the Second Recursion Theorem (*"On Notation for Ordinal Numbers"*, Journal of Symbolic Logic 3, 150–155), establishing that every total computable program transformation admits a semantic fixed point. Beyond its foundational role in computability theory and self-replicating programs (*quines*), Kleene's fixed-point theorem yields an immediate, conceptual proof of **Rice's Theorem** (1953) without any direct reduction from the Halting Problem.

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.KleeneRecursion`), we model an admissible numbering via `KleeneModel` (providing `eval : Nat → Nat → Option Nat`, total computable self-application `diag`, and $s$-$m$-$n$ composition `comp`), and formalize three main results:

1. **Kleene's Recursion Theorem (`kleene_recursion_theorem`)**:
   For every total computable transformation $f$ (represented by index `fIdx` with `eval fIdx x = some (f x)`), there exists an explicit program index $e$ such that
   $$\forall x,\; \varphi_e(x) = \varphi_{f(e)}(x).$$

2. **Constructive Quine Existence (`quine_exists`)**:
   Assuming a total constant-program constructor `constProg`, there exists a self-printing program $q$ whose output on every input $x$ is its own source index `some q`.

3. **Rice's Theorem via Fixed Points (`rice_via_kleene`)**:
   Every nontrivial extensional semantic property $P$ (witnessed by indices $a, b$ with $P(a) \land \neg P(b)$) has no total computable decider.

## Proof Structure

1. **Self-Referential Fixed Point**: Define `h := comp fIdx (diag u)` where `u` is the index of `fun v => comp fIdx (diag v)`. Setting `e := diag u`, unfolding `comp` and `diag` gives `eval e x = eval (f e) x` definitionally (`rfl`), requiring **zero axioms**.
2. **Quine**: Apply `kleene_recursion_theorem` to the constant-program transformation `constProg`, yielding `q` with `eval q x = eval (constProg q) x = some q`.
3. **Rice's Theorem**: Given a hypothetical decider `dec` for $P$, define `swap(e) = b` if `dec(e) = 1` else `a`, and apply `kleene_recursion_theorem` to `swap` to obtain a semantic fixed point contradicting extensionality of $P$.

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms** (`kleene_recursion_theorem` and `quine_exists` depend on **zero axioms**).
- Verified with `lean theorems/71-kleenes-recursion-theorem/Theorem.lean` (exit code 0, zero warnings).
