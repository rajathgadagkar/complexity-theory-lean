# Proof Audit: 56 — Adleman's Theorem ($\mathbf{BPP} \subseteq \mathbf{P/poly}$)

## Verification Summary

- **File**: `theorems/56-adlemans-theorem-bpp-ppoly/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **`sorry` count**: `0`
- **`native_decide` count**: `0`
- **Custom axioms**: `0`

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.AdlemanBPP.sum_weight_allTuples' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.AdlemanBPP.adleman_chernoff_bound' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.AdlemanBPP.adleman_arith' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.AdlemanBPP.adlemans_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Audit Checklist

| Criterion | Status | Notes |
|---|---|---|
| Pure Lean 4 Core (no Mathlib) | PASS | Zero `import` statements |
| Zero `sorry` / `admit` | PASS | Confirmed via `#print axioms` (no `sorryAx`) |
| Zero `native_decide` / `Lean.ofReduceBool` | PASS | Only standard Lean kernel axioms used |
| Mathematical fidelity | PASS | Exact integer MGF Chernoff bound ($32^k$ vs. $25^k$), $6n + 2$ repetition union bound, and universal zero-error advice tuple $r^*$ |
| Pure `Nat` arithmetic | PASS | Zero floating-point or real-analysis dependencies |
