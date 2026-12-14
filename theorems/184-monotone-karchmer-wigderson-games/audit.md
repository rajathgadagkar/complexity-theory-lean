# Verification Audit — Theorem 184: Monotone Karchmer–Wigderson Games (Monotone Formula Depth = Monotone KW Communication)

- **File**: `theorems/184-monotone-karchmer-wigderson-games/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, zero Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **Forbidden Axioms**: None (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler` absent)

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.MonotoneKarchmerWigderson.monoFormula_to_kwProtocol' depends on axioms: [propext]
'ComplexityTheory.MonotoneKarchmerWigderson.kwProtocol_to_monoFormula' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ComplexityTheory.MonotoneKarchmerWigderson.monotone_kw_depth_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
