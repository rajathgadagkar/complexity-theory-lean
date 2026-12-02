# Verification Audit — Theorem 15: Lower Bounds for Parity (Depth-2 & Khrapchenko)

- **File:** `theorems/15-parity-depth2-khrapchenko/Theorem.lean`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Compilation Status:** Passed with exit code `0`, zero warnings, zero `sorry`.

## Axiom Audit (`#print axioms`)

```text
'ComplexityTheory.ParityLowerBounds.parity_flip' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.ParityLowerBounds.parity_dnf_size_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ComplexityTheory.ParityLowerBounds.parity_cnf_size_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ComplexityTheory.ParityLowerBounds.khrapchenko_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.ParityLowerBounds.parity_formula_size_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Zero `sorry` / `sorryAx` | Pass | Verified by Lean compiler and `#print axioms`. |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | Pass | Pure kernel proofs only. |
| Zero custom `axiom` declarations | Pass | DNF/CNF exponential bounds and Khrapchenko's quadratic formula bound are proved completely from first principles. |
| Faithful definitions | Pass | Standard DNF/CNF and De Morgan formula semantics with exact leaf-count size $L(F)$. |
