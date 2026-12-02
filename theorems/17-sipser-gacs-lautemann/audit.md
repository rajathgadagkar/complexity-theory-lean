# Verification Audit — Theorem 17: The Sipser–Gács–Lautemann Theorem

- **File:** `theorems/17-sipser-gacs-lautemann/Theorem.lean`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Compilation Status:** Passed with exit code `0`, zero warnings, zero `sorry`.

## Axiom Audit (`#print axioms`)

```text
'ComplexityTheory.SipserGacsLautemann.count_vxor_eq' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.SipserGacsLautemann.count_allTuples_pred' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.SipserGacsLautemann.small_set_no_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.SipserGacsLautemann.large_set_exists_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.SipserGacsLautemann.lautemann_bpp_characterization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ComplexityTheory.SipserGacsLautemann.bpp_subset_sigma2_inter_pi2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Zero `sorry` / `sorryAx` | Pass | Verified by Lean compiler and `#print axioms`. |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | Pass | Pure kernel proofs only. |
| Zero custom `axiom` declarations | Pass | Lautemann's covering lemma, XOR symmetry, product counting, and BPP parameter bounds are proved from first principles over `Nat`. |
| Faithful definitions | Pass | Exact XOR-shift covering characterization of $\mathbf{BPP}$ inside $\mathbf{\Sigma_2^p} \cap \mathbf{\Pi_2^p}$. |
