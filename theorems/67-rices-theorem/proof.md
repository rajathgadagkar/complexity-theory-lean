# Rice's Theorem (Undecidability of Non-Trivial Semantic Properties)

## Historical Context

In 1953, **Henry Gordon Rice** proved in *"Classes of Recursively Enumerable Sets and Their Decision Problems"* (Transactions of the American Mathematical Society 74(2), 358–366) a sweeping generalization of Turing's Halting Theorem: **every nontrivial semantic property of partial computable functions is undecidable**. Whether a program computes the empty function, agrees with a fixed specification, or satisfies any extensional invariant satisfied by some programs and violated by others, no algorithm can decide it from source code alone.

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.RicesTheorem`), we formalize Rice's Theorem and its classic corollaries over an abstract partial-computable model `RiceModel` equipped with:
- `eval : Code → Input → Option Output`,
- `halt_undecidable`: no total Boolean decider `H : Code → Input → Bool` decides `(eval c x).isSome = true`,
- `gate : Code → Input → Code → Code` (effective $s$-$m$-$n$ / Kleene composition): `gate c x d` diverges everywhere if `c` diverges on `x`, and agrees with `d` everywhere if `c` halts on `x`,
- `bot : Code`: canonical always-diverging program (`∀ z, eval bot z = none`).

1. **Rice's Theorem (`rices_theorem`)**:
   For every semantic property `P` (`∀ c₁ c₂, SemEq M c₁ c₂ → (P c₁ ↔ P c₂)`) that is nontrivial (`(∃ c₁, P c₁) ∧ (∃ c₀, ¬ P c₀)`), `¬ IsDecidable M P`.

2. **Undecidability of Emptiness (`emptiness_undecidable`)**:
   Provided at least one program halts on some input, deciding `∀ z, M.eval c z = none` is undecidable.

3. **Undecidability of Program Equivalence (`eq_program_undecidable`)**:
   For any reference program `c_ref` not semantically equivalent to all programs, deciding `SemEq M c c_ref` is undecidable.

## Proof Structure

1. **Reduction from Halting**: Assume a decider `D : Code → Bool` for `P`, with witnesses `P c₁` and `¬ P c₀`.
2. **Case Split on `P M.bot`**:
   - If `P M.bot` holds, then `fun c x => !(D (M.gate c x c₀))` decides Halting: when `c(x)` halts, `gate c x c₀` is semantically equivalent to `c₀` (so `¬ P`, hence `D = false`, `!D = true`); when `c(x)` diverges, `gate c x c₀` is semantically equivalent to `bot` (so `P`, hence `D = true`, `!D = false`).
   - If `¬ P M.bot` holds, then `fun c x => D (M.gate c x c₁)` decides Halting by the symmetric equivalence.
3. **Corollaries**: Both emptiness (`M.bot` vs. a halting witness) and semantic equivalence to `c_ref` (`c_ref` vs. `c_other`) are immediately verified to be semantic and nontrivial, yielding undecidability via `rices_theorem`.

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms**.
- Verified with `lean theorems/67-rices-theorem/Theorem.lean` (exit code 0, zero warnings).
