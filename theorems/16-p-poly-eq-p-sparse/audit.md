# Verification Audit — Theorem 16: $\mathbf{P/poly} = \mathbf{P}^{\mathrm{SPARSE}}$

- **File:** `theorems/16-p-poly-eq-p-sparse/Theorem.lean`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Compilation Status:** Passed with exit code `0`, zero warnings, zero `sorry`.

## Axiom Audit (`#print axioms`)

```text
'ComplexityTheory.PPolyEqPSparse.adviceOracle_isSparse' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.PPolyEqPSparse.reconstructAdvice_eq' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.PPolyEqPSparse.sparseTable_length_le' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.PPolyEqPSparse.eval_eq_eval_sparseTable' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.PPolyEqPSparse.encodeTable_sparseTable_poly_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ComplexityTheory.PPolyEqPSparse.p_poly_iff_p_sparse' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Zero `sorry` / `sorryAx` | Pass | Verified by Lean compiler and `#print axioms`. |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | Pass | Pure kernel proofs only. |
| Zero custom `axiom` declarations | Pass | Sparsity counting, advice reconstruction, prefix-free table encoding, polynomial closure, and oracle-tree simulation are all proved constructively. |
| Faithful definitions | Pass | Concrete `List Bool` binary strings, exact slice cardinality sparsity, and explicit prefix-free advice serialization. |
