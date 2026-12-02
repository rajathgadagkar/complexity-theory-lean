# Verification Audit — Theorem 25: Communication Complexity Log-Rank Lower Bound

- **File:** `theorems/25-communication-log-rank/Theorem.lean`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Compilation Status:** Passed with exit code `0`, zero warnings, zero `sorry`.

## Axiom Audit (`#print axioms`)

```text
'ComplexityTheory.CommunicationLogRank.protocol_hasRankLe_oneLeaves' depends on axioms: [propext, Quot.sound]
'ComplexityTheory.CommunicationLogRank.log_rank_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.CommunicationLogRank.identity_not_rank_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComplexityTheory.CommunicationLogRank.eq_log_rank_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Zero `sorry` / `sorryAx` | Pass | Verified by Lean compiler and `#print axioms`. |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | Pass | Pure kernel proofs only. |
| Zero custom `axiom` declarations | Pass | Protocol factorization (`protocol_hasRankLe_oneLeaves`) is choice-free; Schur-complement full-rank proof holds over any field $F$. |
| Faithful definitions | Pass | Exact Mehlhorn–Schmidt (1982) log-rank lower bound instantiated on $\mathrm{EQ}_n$ over $\mathbb{F}_2$. |
