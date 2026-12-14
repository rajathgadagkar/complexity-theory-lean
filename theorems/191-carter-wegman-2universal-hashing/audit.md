# Verification Audit — Theorem 191: Carter–Wegman 2-Universal Hashing & Expected Collision Bound

- **File**: `theorems/191-carter-wegman-2universal-hashing/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, zero Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **Forbidden Axioms**: None (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler` absent)

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.CarterWegmanHashing.expected_collisions_bound' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.CarterWegmanHashing.exists_injective_hash_when_small' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.CarterWegmanHashing.cw_prime_is_2universal' depends on axioms: [propext, Classical.choice, Quot.sound]
```
