# Linear Speedup & Tape Compression Theorems (Hartmanis–Stearns 1965)

## Historical Context

Juris Hartmanis and Richard E. Stearns (1965) established the foundational constant-factor invariance theorems of Turing machine complexity: enlarging the tape alphabet by grouping $m$ adjacent cells into a single super-symbol compresses space by any constant factor $c$ (**Tape Compression**) and speeds up running time by any constant factor $c$ (**Linear Speedup**), justifying big-$O$ notation in $\mathbf{DTIME}$ and $\mathbf{DSPACE}$.

## Proof Walkthrough

1. **Tape Compression (`tape_compression_exact`, `tape_compression_write_commutes`, `tape_compression_space_bound`)**:
   - Define `packTape m tape b off = tape (b * m + off)` and `unpackTape m hm ctape pos = ctape (pos / m) (pos % m)`.
   - Prove exact round-trip fidelity (`unpack (pack tape) = tape`) and write commutation (`pack (writeCell tape pos a) = writeBlockCell m (pack tape) pos a`).
   - Show that if every visited cell satisfies $\mathrm{pos} < S$, then every visited super-cell satisfies $\mathrm{pos} / m < \lceil S / m \rceil = (S + m - 1) / m$.

2. **Linear Speedup (`linear_speedup_macro_coverage`, `linear_speedup_time_bound`, `linear_speedup_full_bound`)**:
   - Grouping $m = 6c$ consecutive steps into macro-transitions (each scanning the 3-block neighborhood and updating in at most $6$ compressed steps) covers all $T$ steps in $\lceil T / (6c) \rceil$ macro-steps.
   - Prove the exact integer inequality $c \cdot \mathrm{compressedMacroSteps}(T, 6c) \le T + 6c$, and with $n$ input-compression steps plus $2$ output steps, $c \cdot T' \le T + c(n + 8)$.

## Lean 4 Formalization Mapping

- `packTape`, `unpackTape`, `writeCell`, `writeBlockCell`, `compressedMacroSteps`.
- `tape_compression_exact`, `tape_compression_write_commutes`, `tape_compression_space_bound`, `linear_speedup_macro_coverage`, `linear_speedup_time_bound`, `linear_speedup_full_bound`.
