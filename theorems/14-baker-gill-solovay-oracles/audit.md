# Verification Audit — Theorem 14: Baker–Gill–Solovay Theorem

- **File:** `theorems/14-baker-gill-solovay-oracles/Theorem.lean`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Compilation Status:** Passed with exit code `0`, zero warnings, zero `sorry`.

## Axiom Audit (`#print axioms`)

```text
'ComplexityTheory.BakerGillSolovay.exists_oracle_P_eq_NP' does not depend on any axioms
'ComplexityTheory.BakerGillSolovay.exists_unqueried_string' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.BakerGillSolovay.exists_len_exceeding_poly' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.BakerGillSolovay.exists_oracle_P_ne_NP' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Zero `sorry` / `sorryAx` | Pass | Verified by Lean compiler and `#print axioms`. |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | Pass | Pure kernel proofs only. |
| Zero custom `axiom` declarations | Pass | Full stage-by-stage oracle construction (`bgsStage`, `bgsOracle`), prefix stability, unqueried-string pigeonhole, and asymptotic bound proved from first principles. |
| Faithful definitions | Pass | Exact Baker–Gill–Solovay (1975) collapsing and separating oracle constructions (`exists_oracle_P_eq_NP` uses zero axioms). |
