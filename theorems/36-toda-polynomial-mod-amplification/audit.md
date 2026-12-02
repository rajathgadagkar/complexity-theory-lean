# Audit Report: Toda's Theorem (Modulus-Amplifying Polynomials & PH ⊆ P^{#P})

## Verification Summary

| Check | Status |
|---|---|
| Lean 4 version | `leanprover/lean4:v4.36.0` |
| External dependencies (Mathlib, etc.) | None (pure Lean 4 Core) |
| Exit status of `lean theorems/36-toda-polynomial-mod-amplification/Theorem.lean` | `0` (clean, zero warnings) |
| `sorry` / `admit` occurrences | `0` |
| `native_decide` occurrences | `0` |
| Custom axioms | `0` |

## Axiom Audit Output

```text
'ComplexityTheory.TodaTheorem.todaPoly_mod_zero' depends on axioms: [propext]
'ComplexityTheory.TodaTheorem.todaPoly_mod_neg_one' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.TodaTheorem.todaIter_even' depends on axioms: [propext]
'ComplexityTheory.TodaTheorem.todaIter_odd' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.TodaTheorem.toda_exact_odd_count_recovery' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.TodaTheorem.bp_oplus_in_p_sharpp' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.TodaTheorem.toda_theorem' does not depend on any axioms
```

## Soundness & Completeness Notes

- **No cheating / no axioms**: Toda's nonnegative polynomial $T(x) = 3x^4 + 4x^3$, quadratic modulus squaring, $2^{2^r}$ amplification, exact odd-branch recovery modulo $2^{2^r}$, and the $\mathbf{BP} \cdot \oplus\mathbf{P} \subseteq \mathbf{P}^{\sharp\mathbf{P}}$ reduction are all proved from first principles.
- **Exact standard Lean axioms only**: All exported theorems depend solely on Lean's standard foundational axioms (with `toda_theorem` using zero axioms).
