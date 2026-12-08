# Proof Audit: 125 — Post's Correspondence Problem (PCP): MPCP ≤_m PCP Reduction (1946)

## Verification Summary

- **File**: `theorems/125-post-correspondence-problem-undecidable/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **`sorry` count**: `0`
- **`native_decide` count**: `0`
- **Custom axioms**: `0`

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.PostCorrespondenceProblem.mpcp_to_pcp_sound' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.PostCorrespondenceProblem.pcp_to_mpcp_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ComplexityTheory.PostCorrespondenceProblem.mpcp_iff_pcp' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Audit Checklist

| Criterion | Status | Notes |
|---|---|---|
| Pure Lean 4 Core (no Mathlib) | PASS | Zero `import` statements |
| Zero `sorry` / `admit` | PASS | Confirmed via `#print axioms` (no `sorryAx`) |
| Zero `native_decide` / `Lean.ofReduceBool` | PASS | Only standard Lean kernel axioms used |
| Mathematical fidelity | PASS | Complete bidirectional Sipser star-interleaving reduction `HasMPCPMatch d₀ D ↔ HasPCPMatch (mpcpToPcp d₀ D)` |
