# Verification Audit — Theorem 10: Immerman–Szelepcsényi Theorem ($\mathbf{NL} = \mathbf{coNL}$)

- **File:** `theorems/10-immerman-szelepcsenyi-nl-conl/Theorem.lean`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Compilation Status:** Passed with exit code `0`, zero warnings, zero `sorry`.

## Axiom Audit (`#print axioms`)

```text
'ComplexityTheory.ImmermanSzelepcsenyi.reachCount_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.ImmermanSzelepcsenyi.not_reachWithin_succ_iff_cert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ComplexityTheory.ImmermanSzelepcsenyi.reachCount_succ_iff_cert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ComplexityTheory.ImmermanSzelepcsenyi.not_reachable_iff_cert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ComplexityTheory.ImmermanSzelepcsenyi.nl_eq_conl' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Zero `sorry` / `sorryAx` | Pass | Verified by Lean compiler and `#print axioms`. |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | Pass | Pure kernel proofs only. |
| Zero custom `axiom` declarations | Pass | Exact exhaustive-witness lemma, inductive counting step, non-reachability certificates, and `NL = coNL` closure proved from first principles. |
| Faithful definitions | Pass | Captures the exact Immerman–Szelepcsényi (1987/1988) counting invariant $c_0 = 1, c_k \mapsto c_{k+1}$. |
