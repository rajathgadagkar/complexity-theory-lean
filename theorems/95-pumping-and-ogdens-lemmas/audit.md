# Proof Audit: 95 — The Pumping Lemma (Regular & Context-Free) and Ogden's Lemma

## Verification Summary

- **File**: `theorems/95-pumping-and-ogdens-lemmas/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **`sorry` count**: `0`
- **`native_decide` count**: `0`
- **Custom axioms**: `0`

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.PumpingAndOgdens.regular_pumping_lemma' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.PumpingAndOgdens.cfg_ogden_lemma' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.PumpingAndOgdens.cfg_pumping_lemma' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Audit Checklist

| Criterion | Status | Notes |
|---|---|---|
| Pure Lean 4 Core (no Mathlib) | PASS | Zero `import` statements |
| Zero `sorry` / `admit` | PASS | Confirmed via `#print axioms` (no `sorryAx`) |
| Zero `native_decide` / `Lean.ofReduceBool` | PASS | Only standard Lean kernel axioms used |
| Mathematical fidelity | PASS | DFA prefix pigeonhole, minimal heavy subtree + branch-chain pigeonhole for Ogden's Lemma, and CFG pumping corollary |
