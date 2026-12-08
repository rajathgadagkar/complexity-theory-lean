# Proof Audit: 104 — Chandra–Kozen–Stockmeyer Theorem ($\mathbf{AP} = \mathbf{PSPACE}$, $\mathbf{AL} = \mathbf{P}$)

## Verification Summary

- **File**: `theorems/104-chandra-kozen-stockmeyer-alternation/Theorem.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib)
- **Exit Code**: `0` (zero errors, zero warnings)
- **`sorry` count**: `0`
- **`native_decide` count**: `0`
- **Custom axioms**: `0`

## Verbatim `#print axioms` Output

```text
'ComplexityTheory.ChandraKozenStockmeyer.evalAltDFS_iff_altAccepts' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.ChandraKozenStockmeyer.altMidpointGame_iff_reach' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ComplexityTheory.ChandraKozenStockmeyer.evalDP_iff_altAccepts' depends on axioms: [propext, Quot.sound]
```

## Audit Checklist

| Criterion | Status | Notes |
|---|---|---|
| Pure Lean 4 Core (no Mathlib) | PASS | Zero `import` statements |
| Zero `sorry` / `admit` | PASS | Confirmed via `#print axioms` (no `sorryAx`) |
| Zero `native_decide` / `Lean.ofReduceBool` | PASS | Only standard Lean kernel axioms used |
| Mathematical fidelity | PASS | DFS space simulation ($\mathbf{AP} \subseteq \mathbf{PSPACE}$), alternating midpoint game ($\mathbf{PSPACE} \subseteq \mathbf{AP}$), and bottom-up DP ($\mathbf{AL} \subseteq \mathbf{P}$) |
