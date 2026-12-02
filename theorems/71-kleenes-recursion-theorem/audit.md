# Proof Audit: 71 — Kleene's Recursion Theorem

## Verification Summary

- **File**: `theorems/71-kleenes-recursion-theorem/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **`sorry` count**: `0`
- **`native_decide` count**: `0`
- **Custom axioms**: `0`

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.KleeneRecursion.kleene_recursion_theorem' does not depend on any axioms
'ComplexityTheory.KleeneRecursion.quine_exists' does not depend on any axioms
'ComplexityTheory.KleeneRecursion.rice_via_kleene' depends on axioms: [propext]
```

## Audit Checklist

| Criterion | Status | Notes |
|---|---|---|
| Pure Lean 4 Core (no Mathlib) | PASS | Zero `import` statements |
| Zero `sorry` / `admit` | PASS | Confirmed via `#print axioms` (no `sorryAx`) |
| Zero `native_decide` / `Lean.ofReduceBool` | PASS | `kleene_recursion_theorem` and `quine_exists` depend on **zero axioms** |
| Mathematical fidelity | PASS | $s$-$m$-$n$ diagonal fixed-point construction, self-reproducing quine existence, and Rice's Theorem via fixed points |
