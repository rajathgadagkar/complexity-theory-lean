# Verification Audit — Theorem 26: Randomized Communication Complexity & Newman's Theorem

- **File:** `theorems/26-randomized-comm-newman/Theorem.lean`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Compilation Status:** Passed with exit code `0`, zero warnings, zero `sorry`.

## Axiom Audit (`#print axioms`)

```text
'ComplexityTheory.RandomizedCommNewman.eq_pub_completeness' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.RandomizedCommNewman.eq_pub_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.RandomizedCommNewman.eq_pub_amplified' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.RandomizedCommNewman.sum_weight_allTuples' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.RandomizedCommNewman.chernoff_one_twelfth' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.RandomizedCommNewman.newmans_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.RandomizedCommNewman.newmans_theorem_nbit' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Zero `sorry` / `sorryAx` | Pass | Verified by Lean compiler and `#print axioms`. |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | Pass | Pure kernel proofs only. |
| Zero custom `axiom` declarations | Pass | Pure-`Nat` exponential Chernoff bound (`2 · 125 < 256`) and full Newman's Theorem proved without real analysis or floating point. |
| Faithful definitions | Pass | Exact 1-bit/$k$-bit public-coin $\mathrm{EQ}_n$ protocol and Newman's $O(n)$-sample ($O(\log n)$-bit) public-to-private simulation. |
