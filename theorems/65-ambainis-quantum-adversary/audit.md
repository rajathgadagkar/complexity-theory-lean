# Proof Audit: 65 — Ambainis's Quantum Adversary Bound

## Verification Summary

- **File**: `theorems/65-ambainis-quantum-adversary/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **`sorry` count**: `0`
- **`native_decide` count**: `0`
- **Custom axioms**: `0`

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.AmbainisAdversary.cauchy_schwarz_int' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.AmbainisAdversary.ambainis_telescoping_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ComplexityTheory.AmbainisAdversary.ambainis_adversary_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ComplexityTheory.AmbainisAdversary.quantum_or_adversary_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Audit Checklist

| Criterion | Status | Notes |
|---|---|---|
| Pure Lean 4 Core (no Mathlib) | PASS | Zero `import` statements |
| Zero `sorry` / `admit` | PASS | Confirmed via `#print axioms` (no `sorryAx`) |
| Zero `native_decide` / `Lean.ofReduceBool` | PASS | Only standard Lean kernel axioms used |
| Mathematical fidelity | PASS | Lagrange Cauchy–Schwarz, telescoping progress bound, general adversary lower bound, and $\Omega(\sqrt{n})$ search bound |
| Exact integer arithmetic | PASS | Zero floating-point approximations |
