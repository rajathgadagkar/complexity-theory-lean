# Verification Audit — Theorem 13: Karchmer–Wigderson Games

- **File:** `theorems/13-karchmer-wigderson-games/Theorem.lean`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Compilation Status:** Passed with exit code `0`, zero warnings, zero `sorry`.

## Axiom Audit (`#print axioms`)

```text
'ComplexityTheory.KarchmerWigderson.formula_to_kwProtocol' depends on axioms: [propext]
'ComplexityTheory.KarchmerWigderson.kwProtocol_to_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.KarchmerWigderson.karchmer_wigderson_theorem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Zero `sorry` / `sorryAx` | Pass | Verified by Lean compiler and `#print axioms`. |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | Pass | Pure kernel proofs only. |
| Zero custom `axiom` declarations | Pass | Both directions proved by clean structural induction on `DMFormula n` and `KWProtocol n`. |
| Faithful definitions | Pass | Exact Karchmer–Wigderson (1988) correspondence between De Morgan formula depth and deterministic communication depth. |
