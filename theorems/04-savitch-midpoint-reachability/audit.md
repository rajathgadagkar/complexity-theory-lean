# Verification Audit — Theorem 4: Savitch's Midpoint Reachability & $\mathbf{PSPACE} = \mathbf{NPSPACE}$

- **File:** `theorems/04-savitch-midpoint-reachability/Theorem.lean`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Compilation Status:** Passed with exit code `0`, zero warnings, zero `sorry`.

## Axiom Audit (`#print axioms`)

```text
'ComplexityTheory.Savitch.reachPow_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.Savitch.reachPow_succ_iff' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.Savitch.reachable_iff_reachWithin_pred' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.Savitch.reachable_iff_reachPow' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.Savitch.savitchRec_iff_reachPow' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.Savitch.pspace_eq_npspace' depends on axioms: [propext, Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Zero `sorry` / `sorryAx` | Pass | Verified by Lean compiler and `#print axioms`. |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | Pass | Pure kernel proofs only. |
| Zero custom `axiom` declarations | Pass | Pigeonhole principle, walk shortening, midpoint recursion, executable `savitchRec`, and `log2_le_pow` are all proved from first principles. |
| Faithful definitions | Pass | Exact midpoint recursion `ReachPow` and executable `savitchRec` matching Savitch (1970). |
