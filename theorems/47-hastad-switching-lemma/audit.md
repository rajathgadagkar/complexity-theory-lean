# Proof Audit: 47 — Håstad's Switching Lemma & Canonical Decision Trees

## Verification Summary

- **File**: `theorems/47-hastad-switching-lemma/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **`sorry` count**: `0`
- **`native_decide` count**: `0`
- **Custom axioms**: `0`

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.HastadSwitching.dt_to_dnf_correct' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.HastadSwitching.dt_to_dnf_width' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.HastadSwitching.dt_to_cnf_correct' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.HastadSwitching.dt_to_cnf_width' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.HastadSwitching.eval_restrictDNF' depends on axioms: [propext]
'ComplexityTheory.HastadSwitching.razborov_switching_encoding_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ComplexityTheory.HastadSwitching.hastad_switching_lemma' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Audit Checklist

| Criterion | Status | Notes |
|---|---|---|
| Pure Lean 4 Core (no Mathlib) | PASS | Zero `import` statements |
| Zero `sorry` / `admit` | PASS | Confirmed via `#print axioms` (no `sorryAx`) |
| Zero `native_decide` / `Lean.ofReduceBool` | PASS | Only standard Lean kernel axioms used |
| Mathematical fidelity | PASS | Exact decision-tree-to-DNF/CNF switching, restriction soundness, and Razborov's injective encoding counting bound |
| Constructive core | PASS | All DNF/CNF switching and restriction theorems use zero `Classical.choice` |
