# Proof Audit: 129 — Linear Speedup & Tape Compression Theorems (Hartmanis–Stearns 1965)

## Verification Summary

- **File**: `theorems/129-linear-speedup-tape-compression/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **`sorry` count**: `0`
- **`native_decide` count**: `0`
- **Custom axioms**: `0`

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.LinearSpeedupTapeCompression.tape_compression_exact' depends on axioms: [propext]
'ComplexityTheory.LinearSpeedupTapeCompression.tape_compression_write_commutes' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.LinearSpeedupTapeCompression.tape_compression_space_bound' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.LinearSpeedupTapeCompression.linear_speedup_macro_coverage' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.LinearSpeedupTapeCompression.linear_speedup_time_bound' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.LinearSpeedupTapeCompression.linear_speedup_full_bound' depends on axioms: [propext, Quot.sound]
```

## Audit Checklist

| Criterion | Status | Notes |
|---|---|---|
| Pure Lean 4 Core (no Mathlib) | PASS | Zero `import` statements |
| Zero `sorry` / `admit` | PASS | Confirmed via `#print axioms` (no `sorryAx`) |
| Zero `native_decide` / `Lean.ofReduceBool` | PASS | 100% constructive (`[propext]` / `[propext, Quot.sound]`, zero `Classical.choice`) |
| Mathematical fidelity | PASS | Exact super-symbol tape compression fidelity, $\lceil S/m \rceil$ space bound, and $6c$-block linear speedup |
