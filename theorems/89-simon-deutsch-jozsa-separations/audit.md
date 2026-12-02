# Proof Audit: 89 — Deutsch–Jozsa & Simon's Quantum Query Separations

## Verification Summary

- **File**: `theorems/89-simon-deutsch-jozsa-separations/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **`sorry` count**: `0`
- **`native_decide` count**: `0`
- **Custom axioms**: `0`

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.SimonDeutschJozsa.deutsch_jozsa_quantum_exact' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.SimonDeutschJozsa.deutsch_jozsa_det_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ComplexityTheory.SimonDeutschJozsa.simon_quantum_orthogonality' depends on axioms: [propext]
'ComplexityTheory.SimonDeutschJozsa.simon_classical_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Audit Checklist

| Criterion | Status | Notes |
|---|---|---|
| Pure Lean 4 Core (no Mathlib) | PASS | Zero `import` statements |
| Zero `sorry` / `admit` | PASS | Confirmed via `#print axioms` (no `sorryAx`) |
| Zero `native_decide` / `Lean.ofReduceBool` | PASS | Only standard Lean kernel axioms used |
| Mathematical fidelity | PASS | Exact Walsh–Hadamard interference, $2^{n-1}+1$ DJ bound, and $\binom{q}{2} < 2^n - 1$ Simon bound |
