# Proof of Theorem 159: Post's Functional Completeness Theorem & Maximal Clones

## 1. Theorem Statements

1. **Post Necessity (`post_necessity`)**: Every Boolean formula built exclusively from connectives in any one of the five maximal clones — $T_0$ (`BinPres0`), $T_1$ (`BinPres1`), $M$ (`BinMono`), $S$ (`BinSelfDual`), or $L$ (`BinAffine`) — stays inside that clone and therefore omits at least one Boolean function (`true`, `false`, `¬x`, `false`, or `x₀ ∧ x₁` respectively).
2. **Escape from All Five Clones (`nand_escapes_all_five`, `nor_escapes_all_five`)**: Both `NAND` and `NOR` lie outside all five maximal clones.
3. **Constructive Functional Completeness (`nand_functionally_complete`, `nor_functionally_complete`)**: Every $(n+1)$-ary Boolean function $f : \{0, 1\}^{n+1} 	o \{0, 1\}$ is computed by a pure `NAND` formula and by a pure `NOR` formula.

## 2. Proof Architecture

- **Clone Closure**: Structural induction on `BForm n` proves closure for $T_0, T_1, M, S$; for $L$ (`clone_affine`), `finXor_xor`, `finXor_and_const`, and `finXor_single` establish $\mathrm{GF}(2)$-linearity under arbitrary composition.
- **Shannon Expansion over NAND & NOR**: Constructing `not`, `and`, `or`, `constTrue`, `constFalse`, and `ite` purely from `NAND` yields a Shannon-expansion induction on $n$, and translating each `NAND` gate via `NandForm.toNor` immediately proves completeness of `NOR`.
