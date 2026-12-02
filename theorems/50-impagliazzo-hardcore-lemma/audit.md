# Proof Audit: 50 — Impagliazzo's Hardcore Lemma & Hardcore-to-XOR Amplification

## Verification Summary

- **File**: `theorems/50-impagliazzo-hardcore-lemma/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **`sorry` count**: `0`
- **`native_decide` count**: `0`
- **Custom axioms**: `0`

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.ImpagliazzoHardcore.maj_err_implies_corr_nonpos' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.ImpagliazzoHardcore.impagliazzo_majority_error_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ComplexityTheory.ImpagliazzoHardcore.impagliazzo_hardcore_lemma' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ComplexityTheory.ImpagliazzoHardcore.impagliazzo_minimax_hardcore_set' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ComplexityTheory.ImpagliazzoHardcore.hardcore_miss_decay' depends on axioms: [propext]
```

## Audit Checklist

| Criterion | Status | Notes |
|---|---|---|
| Pure Lean 4 Core (no Mathlib) | PASS | Zero `import` statements |
| Zero `sorry` / `admit` | PASS | Confirmed via `#print axioms` (no `sorryAx`) |
| Zero `native_decide` / `Lean.ofReduceBool` | PASS | Only standard Lean kernel axioms used |
| Mathematical fidelity | PASS | Exact integer majority-combining error bound, contrapositive hardcore lemma, minimax hardcore extraction, and $(1 - \delta)^k$ XOR miss decay |
| Exact integer arithmetic | PASS | Zero floating-point approximations |
