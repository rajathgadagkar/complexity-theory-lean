# Proof Audit: 72 — The Myhill–Nerode Theorem

## Verification Summary

- **File**: `theorems/72-myhill-nerode-theorem/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **`sorry` count**: `0`
- **`native_decide` count**: `0`
- **Custom axioms**: `0`

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.MyhillNerode.myhill_nerode_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.MyhillNerode.nerode_finite_index_implies_dfa' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ComplexityTheory.MyhillNerode.anbn_not_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Audit Checklist

| Criterion | Status | Notes |
|---|---|---|
| Pure Lean 4 Core (no Mathlib) | PASS | Zero `import` statements |
| Zero `sorry` / `admit` | PASS | Confirmed via `#print axioms` (no `sorryAx`) |
| Zero `native_decide` / `Lean.ofReduceBool` | PASS | Only standard Lean kernel axioms used |
| Mathematical fidelity | PASS | Nerode right-congruence, minimal DFA lower bound, canonical quotient DFA construction, and non-regularity of $\{0^k 1^k\}$ |
