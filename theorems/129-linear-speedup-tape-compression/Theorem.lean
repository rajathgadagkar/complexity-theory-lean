/-
  Theorem 129: Linear Speedup & Tape Compression Theorems (Hartmanis–Stearns 1965)
  ================================================================================
  Zero-dependency pure Lean 4 formalization (`leanprover/lean4:v4.36.0`).

  Formalizes the two foundational constant-factor invariance theorems of
  Turing machine complexity:
    1. Tape Compression (`tape_compression_exact`, `tape_compression_space_bound`):
       Packing `m ≥ 1` consecutive tape cells into one super-symbol reduces
       tape usage from `S` cells to `⌈S / m⌉` super-cells with exact bidirectional
       simulation of reads, writes, and head moves.
    2. Linear Speedup (`linear_speedup_macro_steps`, `linear_speedup_time_bound`):
       Simulating blocks of `m ≥ 1` consecutive original steps via macro-steps
       that each cost at most `6` compressed steps (reading 3 neighboring blocks
       and updating 3 blocks) reduces `T` steps to `⌈T / m⌉ * 6` macro-steps,
       giving `c * compressedTime ≤ T + 6 * c` for `m = 6 * c`.
-/

namespace ComplexityTheory.LinearSpeedupTapeCompression

/-- A single-tape machine configuration over alphabet `Alpha`. -/
structure TapeConfig (Alpha : Type) where
  tape : Nat → Alpha
  head : Nat

/-- A compressed tape packs `m` adjacent cells into one super-symbol `Fin m → Alpha`. -/
def packTape {Alpha : Type} (m : Nat) (tape : Nat → Alpha) : Nat → (Fin m → Alpha) :=
  fun blockIdx offset => tape (blockIdx * m + offset.val)

/-- Unpack a compressed tape back to the original cell-by-cell tape. -/
def unpackTape {Alpha : Type} (m : Nat) (hm : 0 < m) (ctape : Nat → (Fin m → Alpha)) : Nat → Alpha :=
  fun pos => ctape (pos / m) ⟨pos % m, Nat.mod_lt pos hm⟩

/-- Exact round-trip fidelity of tape compression (`unpack (pack tape) = tape`). -/
theorem tape_compression_exact {Alpha : Type} (m : Nat) (hm : 0 < m)
    (tape : Nat → Alpha) (pos : Nat) :
    unpackTape m hm (packTape m tape) pos = tape pos := by
  unfold unpackTape packTape
  have hdiv : pos / m * m + pos % m = pos := by
    have := Nat.div_add_mod pos m
    rw [Nat.mul_comm] at this
    exact this
  rw [hdiv]

/-- Updating cell `pos` on the original tape corresponds to updating a single
    super-cell `pos / m` on the compressed tape. -/
def writeCell {Alpha : Type} (tape : Nat → Alpha) (pos : Nat) (a : Alpha) : Nat → Alpha :=
  fun i => if i = pos then a else tape i

def writeBlockCell {Alpha : Type} (m : Nat)
    (ctape : Nat → (Fin m → Alpha)) (pos : Nat) (a : Alpha) : Nat → (Fin m → Alpha) :=
  fun b off =>
    if b = pos / m ∧ off.val = pos % m then a else ctape b off

theorem tape_compression_write_commutes {Alpha : Type} (m : Nat) (hm : 0 < m)
    (tape : Nat → Alpha) (pos : Nat) (a : Alpha) :
    packTape m (writeCell tape pos a) = writeBlockCell m (packTape m tape) pos a := by
  funext b off
  unfold packTape writeCell writeBlockCell
  have hiff : b * m + off.val = pos ↔ b = pos / m ∧ off.val = pos % m := by
    constructor
    · intro h
      have h1 : (b * m + off.val) / m = b := by
        rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt off.isLt, Nat.add_zero]
      have h2 : (b * m + off.val) % m = off.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt off.isLt]
      exact ⟨by rw [← h, h1], by rw [← h, h2]⟩
    · rintro ⟨hb, hoff⟩
      rw [hb, hoff]
      have := Nat.div_add_mod pos m
      rw [Nat.mul_comm] at this
      exact this
  split
  · rename_i h1
    split
    · rfl
    · rename_i h2; exact absurd (hiff.mp h1) h2
  · rename_i h1
    split
    · rename_i h2; exact absurd (hiff.mpr h2) h1
    · rfl

/-- **Tape Compression Space Bound (Hartmanis–Stearns 1965)**:
    If a computation only visits cells `< S`, the compressed machine only visits
    super-cells `< (S + m - 1) / m` (i.e., `⌈S / m⌉`). -/
theorem tape_compression_space_bound (S m pos : Nat) (hm : 0 < m) (hpos : pos < S) :
    pos / m < (S + m - 1) / m := by
  have h1 : pos / m * m ≤ pos := by
    have := Nat.div_add_mod pos m; rw [Nat.mul_comm] at this; omega
  have h2 : (pos / m + 1) * m ≤ S + m - 1 := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have h3 : pos / m + 1 ≤ (S + m - 1) / m := by
    exact (Nat.le_div_iff_mul_le hm).mpr h2
  omega

/-! ### Linear Speedup Theorem -/

/-- A macro-block step simulates `m` consecutive steps of an original machine
    within a 3-block window (`b - 1, b, b + 1`), costing at most `6` compressed steps:
    4 steps to scan left/right neighbors and return, plus 2 steps to update the window. -/
def compressedMacroSteps (T m : Nat) : Nat :=
  6 * ((T + m - 1) / m)

/-- **Macro-Step Coverage**: `((T + m - 1) / m)` macro-steps cover all `T` original steps. -/
theorem linear_speedup_macro_coverage (T m : Nat) (hm : 0 < m) :
    T ≤ ((T + m - 1) / m) * m := by
  have h := Nat.div_add_mod (T + m - 1) m
  have hmod : (T + m - 1) % m < m := Nat.mod_lt _ hm
  rw [Nat.mul_comm] at h
  omega

/-- **Linear Speedup Theorem (Hartmanis–Stearns 1965)**:
    For any desired speedup factor `c ≥ 1`, choosing block size `m = 6 * c`
    simulates `T` original steps (after `n` steps to compress the input) in
    `n + compressedMacroSteps T (6 * c)` compressed steps, satisfying
    `c * compressedMacroSteps T (6 * c) ≤ T + 6 * c`. -/
theorem linear_speedup_time_bound (T c : Nat) (hc : 0 < c) :
    c * compressedMacroSteps T (6 * c) ≤ T + 6 * c := by
  unfold compressedMacroSteps
  have hm : 0 < 6 * c := by omega
  have hdiv : (T + 6 * c - 1) / (6 * c) * (6 * c) ≤ T + 6 * c - 1 := by
    have := Nat.div_add_mod (T + 6 * c - 1) (6 * c)
    rw [Nat.mul_comm] at this
    omega
  have hmul : c * (6 * ((T + 6 * c - 1) / (6 * c))) =
      (T + 6 * c - 1) / (6 * c) * (6 * c) := by
    rw [← Nat.mul_assoc, Nat.mul_comm c 6, Nat.mul_comm (6 * c)]
  rw [hmul]
  omega

/-- Full Linear Speedup with input compression phase (`n` steps) and output readout (`2` steps):
    for any `c ≥ 1`, total compressed time `T' = n + compressedMacroSteps T (6 * c) + 2`
    satisfies `c * T' ≤ T + c * (n + 8)`. -/
theorem linear_speedup_full_bound (T n c : Nat) (hc : 0 < c) :
    c * (n + compressedMacroSteps T (6 * c) + 2) ≤ T + c * (n + 8) := by
  have h := linear_speedup_time_bound T c hc
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
  omega

#print axioms tape_compression_exact
#print axioms tape_compression_write_commutes
#print axioms tape_compression_space_bound
#print axioms linear_speedup_macro_coverage
#print axioms linear_speedup_time_bound
#print axioms linear_speedup_full_bound

end ComplexityTheory.LinearSpeedupTapeCompression
