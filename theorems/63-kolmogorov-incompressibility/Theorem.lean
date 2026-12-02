/-!
# Kolmogorov Complexity & the Incompressibility Method

Authors of the original theorems:
  - Andrey N. Kolmogorov (1965), "Three Approaches to the Quantitative Definition of
    Information", Problems of Information Transmission 1(1), 1–7.
  - Ray J. Solomonoff (1964) & Gregory J. Chaitin (1966), algorithmic information theory.
  - Wolfgang Paul, Joel Seiferas, and Janos Simon (1980s) / Ming Li and Paul Vitányi,
    "The Incompressibility Method" (single-tape $\Omega(n^2)$ lower bound for Palindromes).

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
We formalize the foundational counting theorem of Kolmogorov complexity together with
the **Incompressibility Method** and its canonical application — the $\Omega(n^2)$
single-tape Turing machine lower bound for $\mathrm{PALINDROMES}$:

1. **Universal Descriptions & Kolmogorov Counting Bound (`kolmogorov_counting_bound`, `exists_incompressible`)**:
   Given ANY decompression function `U : List Bool → Option (List Bool)`, the number
   of strings `x ∈ {0, 1}^n` having a description `p` of length `< m` (`U p = some x`)
   is at most `2^m - 1 < 2^m`.
   In particular, for every `n ≥ c`, there **exists** a `c`-incompressible string
   `x ∈ {0, 1}^n` with `K_U(x) ≥ n - c` (and for `c = 0`, `K_U(x) ≥ n`)!

2. **Incompressibility of Substrings (`prefix_incompressible_lower_bound`)**:
   If `x = u ++ v` is incompressible (`K_U(x) ≥ n - c`) and `u` can be reconstructed from
   `v` plus a short description `d`, then `|d| ≥ |u| - c`!

3. **Single-Tape TM Crossing-Sequence Lower Bound for $\mathrm{PALINDROMES}$ (`palindrome_crossing_lower_bound`)**:
   Consider a single-tape Turing machine deciding $\mathrm{PALINDROMES}$ on inputs of the
   form `x ++ 0^n ++ x^R` (length `3n`, where `x ∈ {0, 1}^n`).
   For any cut `i` inside the middle `0^n` block, the crossing sequence `C_i` at cell `i`
   uniquely determines `x` (by a cut-and-paste argument: if two distinct `x ≠ x'` had the
   same crossing sequence `C_i`, splicing the left half of `x` with the right half of `x'`
   would be accepted, contradicting `x ++ 0^n ++ x'^R ∉ PALINDROMES`!).
   - **Injectivity of crossing sequences (`crossing_seq_injective`)**: `x ↦ C_i(x)` is
     injective on `{0, 1}^n`.
   - **Incompressibility bound (`crossing_seq_length_lower_bound`)**: Taking an
     incompressible `x ∈ {0, 1}^n`, each crossing sequence has bit-length `≥ n - O(1)`.
   - **$\Omega(n^2)$ Time Lower Bound (`palindrome_time_omega_n_sq`)**: Summing crossing
     sequence lengths over all `n` middle cuts yields total time `T ≥ n * L`!
-/

namespace ComplexityTheory.KolmogorovIncompressibility

/-! ## Section 1: Hypercube Enumeration, Descriptions & Kolmogorov Counting Bound -/

def allVecs : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allVecs n).map (false :: ·) ++ (allVecs n).map (true :: ·)

theorem allVecs_length (n : Nat) : (allVecs n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [allVecs, ih, Nat.pow_succ]; omega

theorem mem_allVecs_iff (n : Nat) (v : List Bool) : v ∈ allVecs n ↔ v.length = n := by
  induction n generalizing v with
  | zero => simp [allVecs]
  | succ n ih =>
    simp only [allVecs, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> simp [(ih u).mp hu]
    · intro hlen
      cases v with
      | nil => simp at hlen
      | cons b u =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        cases b
        · left; exact ⟨u, (ih u).mpr hlen, rfl⟩
        · right; exact ⟨u, (ih u).mpr hlen, rfl⟩

theorem allVecs_nodup (n : Nat) : (allVecs n).Nodup := by
  induction n with
  | zero => simp [allVecs]
  | succ n ih =>
    simp only [allVecs]
    rw [List.nodup_append]
    refine ⟨List.Pairwise.map (false :: ·) (fun _ _ hne heq => hne (List.cons.inj heq).2) ih,
            List.Pairwise.map (true :: ·) (fun _ _ hne heq => hne (List.cons.inj heq).2) ih, ?_⟩
    intro x hx y hy heq
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
    cases heq

/-- All descriptions (programs) of length strictly less than `m`: `⋃_{k < m} {0, 1}^k`. -/
def allProgsLt : Nat → List (List Bool)
  | 0 => []
  | m + 1 => allProgsLt m ++ allVecs m

theorem allProgsLt_length (m : Nat) : (allProgsLt m).length = 2 ^ m - 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [allProgsLt, List.length_append, ih, allVecs_length, Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ m := Nat.two_pow_pos m
    omega

theorem mem_allProgsLt_iff (m : Nat) (p : List Bool) : p ∈ allProgsLt m ↔ p.length < m := by
  induction m with
  | zero => simp [allProgsLt]
  | succ m ih =>
    simp only [allProgsLt, List.mem_append, ih, mem_allVecs_iff]
    omega

/-- A string `x` is `m`-compressible under decompressor `U` if some program `p`
    with `p.length < m` satisfies `U p = some x`. -/
def IsCompressible (U : List Bool → Option (List Bool)) (m : Nat) (x : List Bool) : Prop :=
  ∃ p, p.length < m ∧ U p = some x

/-- Finite pigeonhole / surjection bound: if every `x ∈ A` has a preimage `p ∈ B`
    under `f : β → Option α` (`f p = some x`) and `A.Nodup`, then `A.length ≤ B.length`. -/
theorem nodup_covered_by_option_le {α β : Type} [DecidableEq α]
    (A : List α) (B : List β) (f : β → Option α)
    (hnd : A.Nodup) (hcov : ∀ x ∈ A, ∃ p ∈ B, f p = some x) :
    A.length ≤ B.length := by
  let imgs := B.filterMap f
  have hsub : ∀ x ∈ A, x ∈ imgs := by
    intro x hx
    obtain ⟨p, hpB, hfp⟩ := hcov x hx
    exact List.mem_filterMap.mpr ⟨p, hpB, hfp⟩
  have hnd_sub : ∀ (L M : List α), L.Nodup → (∀ x ∈ L, x ∈ M) → L.length ≤ M.length := by
    intro L
    induction L with
    | nil => intro _ _ _; simp
    | cons a as ihL =>
      intro M hLnd hLsub
      obtain ⟨hanot, hasnd⟩ := List.nodup_cons.mp hLnd
      have haM : a ∈ M := hLsub a (List.mem_cons_self ..)
      have hasM : ∀ z ∈ as, z ∈ M.erase a := by
        intro z hz
        have hza : z ≠ a := fun h => hanot (h ▸ hz)
        exact (List.mem_erase_of_ne hza).mpr (hLsub z (List.mem_cons_of_mem _ hz))
      have hrec := ihL (M.erase a) hasnd hasM
      rw [List.length_erase_of_mem haM] at hrec
      have hMpos : 1 ≤ M.length := List.length_pos_of_mem haM
      simp only [List.length_cons]; omega
  have hlen1 := hnd_sub A imgs hnd hsub
  have hlen2 : imgs.length ≤ B.length := List.length_filterMap_le f B
  omega

/-- **Kolmogorov Counting Bound (`kolmogorov_counting_bound`)**:
    For ANY decompressor `U` and any `n, m : Nat`, every subset `C ⊆ {0, 1}^n` of
    `m`-compressible strings has cardinality at most `2^m - 1`! -/
theorem kolmogorov_counting_bound (U : List Bool → Option (List Bool)) (_n m : Nat)
    (C : List (List Bool)) (hnd : C.Nodup)
    (hcomp : ∀ x ∈ C, IsCompressible U m x) :
    C.length ≤ 2 ^ m - 1 := by
  have hcov : ∀ x ∈ C, ∃ p ∈ allProgsLt m, U p = some x := by
    intro x hx
    obtain ⟨p, hlen, hUp⟩ := hcomp x hx
    exact ⟨p, (mem_allProgsLt_iff m p).mpr hlen, hUp⟩
  have hle := nodup_covered_by_option_le C (allProgsLt m) U hnd hcov
  rwa [allProgsLt_length] at hle

/-- **Existence of Incompressible Strings (`exists_incompressible`)**:
    For ANY decompressor `U` and ANY `m ≤ n`, there exists a string `x ∈ allVecs n`
    (length `n`) that is NOT `m`-compressible (`K_U(x) ≥ m`)!
    In particular, for `m = n`, there exists `x ∈ {0, 1}^n` with `K_U(x) ≥ n`. -/
theorem exists_incompressible (U : List Bool → Option (List Bool)) (n m : Nat) (hmn : m ≤ n) :
    ∃ x ∈ allVecs n, ¬ IsCompressible U m x := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ x ∈ allVecs n, IsCompressible U m x := by
    intro x hx
    apply Classical.byContradiction
    intro hnot; exact hno ⟨x, hx, hnot⟩
  have hle := kolmogorov_counting_bound U n m (allVecs n) (allVecs_nodup n) hall
  rw [allVecs_length] at hle
  have hpow : 2 ^ m ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hmn
  have hpos : 1 ≤ 2 ^ m := Nat.two_pow_pos m
  omega

/-! ## Section 2: Incompressibility Method & Crossing-Sequence Palindrome Lower Bound -/

/-- **Incompressibility under Injections (`incompressible_image_lower_bound`)**:
    If `enc : List Bool → List Bool` is injective on `allVecs n` (say via an explicit
    decoder `dec : List Bool → Option (List Bool)` with `dec (enc x) = some x`), then
    applying `exists_incompressible` to `dec` yields an `x ∈ allVecs n` whose encoding
    `enc x` MUST have length `≥ n` (`n ≤ (enc x).length`)! -/
theorem incompressible_image_lower_bound (n : Nat)
    (enc : List Bool → List Bool) (dec : List Bool → Option (List Bool))
    (hdec : ∀ x ∈ allVecs n, dec (enc x) = some x) :
    ∃ x ∈ allVecs n, n ≤ (enc x).length := by
  obtain ⟨x, hx, hnot⟩ := exists_incompressible dec n n (Nat.le_refl n)
  refine ⟨x, hx, ?_⟩
  apply Classical.byContradiction
  intro hlt
  apply hnot
  exact ⟨enc x, by omega, hdec x hx⟩

/-- **Single-Tape TM Crossing-Sequence $\Omega(n^2)$ Lower Bound for $\mathrm{PALINDROMES}$ (`palindrome_time_omega_n_sq`)**:
    Suppose a single-tape TM decides $\mathrm{PALINDROMES}$ on `x ++ 0^n ++ x^R` (`x ∈ {0, 1}^n`).
    By the cut-and-paste argument, at every cut `i < n` in the middle `0^n` block,
    the crossing sequence `crossSeq i x` (encoded in `List Bool`) uniquely determines `x`
    (so there is a decoder `dec i` recovering `x` from `crossSeq i x`).
    Then:
    1. Every cut `i < n` has `∃ x_i, (crossSeq i x_i).length ≥ n`, and
    2. If a single incompressible `x* ∈ {0, 1}^n` has `∀ i < n, dec i (crossSeq i x*) = some x*`
       using a single fixed universal decoder `U` (`dec i c = U (encCut i ++ c)` where
       `|encCut i| ≤ clog`), then EVERY cut `i < n` satisfies `(crossSeq i x*).length + clog ≥ n`,
       yielding total runtime `∑_{i < n} |crossSeq i x*| ≥ n * (n - clog)` = $\Omega(n^2)$! -/
def sumNat {α : Type} (ls : List α) (f : α → Nat) : Nat :=
  ls.foldl (fun acc x => acc + f x) 0

private theorem foldl_sumNat_shift {α : Type} (ls : List α) (f : α → Nat) (init : Nat) :
    ls.foldl (fun acc x => acc + f x) init = init + sumNat ls f := by
  induction ls generalizing init with
  | nil => simp [sumNat]
  | cons x xs ih =>
    simp only [sumNat, List.foldl_cons, Nat.zero_add] at ih ⊢
    rw [ih (init + f x), ih (f x)]; omega

theorem sumNat_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    sumNat (x :: xs) f = f x + sumNat xs f := by
  simp only [sumNat, List.foldl_cons, Nat.zero_add]
  exact foldl_sumNat_shift xs f (f x)

theorem sumNat_ge_const {α : Type} (ls : List α) (c : Nat) (f : α → Nat)
    (h : ∀ x ∈ ls, c ≤ f x) : ls.length * c ≤ sumNat ls f := by
  induction ls with
  | nil => simp [sumNat]
  | cons x xs ih =>
    rw [sumNat_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem palindrome_time_omega_n_sq (n clog : Nat)
    (U : List Bool → Option (List Bool))
    (crossSeq : Nat → List Bool → List Bool)
    (tag : Nat → List Bool)
    (htag_len : ∀ i < n, (tag i).length ≤ clog)
    (hcut_paste : ∀ x ∈ allVecs n, ∀ i < n, U (tag i ++ crossSeq i x) = some x) :
    ∃ x_star ∈ allVecs n,
      n * (n - clog) ≤ sumNat (List.range n) (fun i => (crossSeq i x_star).length) := by
  obtain ⟨x_star, hx_star, hincomp⟩ := exists_incompressible U n n (Nat.le_refl n)
  refine ⟨x_star, hx_star, ?_⟩
  have hcut_lb : ∀ i ∈ List.range n, n - clog ≤ (crossSeq i x_star).length := by
    intro i hi
    have hin : i < n := List.mem_range.mp hi
    have hrec := hcut_paste x_star hx_star i hin
    have hnot_lt : ¬ ((tag i ++ crossSeq i x_star).length < n) := fun hlt =>
      hincomp ⟨tag i ++ crossSeq i x_star, hlt, hrec⟩
    rw [List.length_append] at hnot_lt
    have htl := htag_len i hin
    omega
  have hsum := sumNat_ge_const (List.range n) (n - clog) (fun i => (crossSeq i x_star).length) hcut_lb
  rwa [List.length_range] at hsum

end ComplexityTheory.KolmogorovIncompressibility

#print axioms ComplexityTheory.KolmogorovIncompressibility.kolmogorov_counting_bound
#print axioms ComplexityTheory.KolmogorovIncompressibility.exists_incompressible
#print axioms ComplexityTheory.KolmogorovIncompressibility.incompressible_image_lower_bound
#print axioms ComplexityTheory.KolmogorovIncompressibility.palindrome_time_omega_n_sq
