# Verification Audit — Theorem 3: Karp Reductions ($\mathrm{SAT} \le_p \mathrm{INDSET} / \mathrm{VERTEXCOVER}$)

- **File:** `theorems/03-sat-indset-vertexcover-reductions/Theorem.lean`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Compilation Status:** Passed with exit code `0`, zero warnings, zero `sorry`.

## Axiom Audit (`#print axioms`)

```text
'ComplexityTheory.KarpReductions.isVertexCover_iff_compl_isIndependentSet' depends on axioms: [propext]
'ComplexityTheory.KarpReductions.vertexCover_le_iff_independentSet_ge' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.KarpReductions.sat_iff_indset' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.KarpReductions.sat_iff_vertexCover' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Zero `sorry` / `sorryAx` | Pass | Verified by Lean compiler and `#print axioms`. |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | Pass | Pure kernel proofs only. |
| Zero custom `axiom` declarations | Pass | All finite counting (`card`, `sumFin`, fiber double-counting) proved from first principles. |
| Faithful definitions | Pass | Exact conflict graph `conflictGraph φ` with clause cliques and complementary-literal conflict edges. |
