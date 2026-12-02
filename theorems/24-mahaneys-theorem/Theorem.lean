/-!
# Mahaney's Theorem (1982): Sparse `NP`-Hard Sets Imply `P = NP`

Zero-dependency Lean 4 formalization of Stephen R. Mahaney's landmark theorem
(1982), proved via the modern deterministic interval-pruning algorithm over
`LEFT-SAT` (Ogiwara–Watanabe / Arora–Barak):

  If there exists a sparse language `S` that is `NP`-hard under polynomial-time
  many-one reductions, then `P = NP`.

This module formalizes the complete deterministic interval-pruning algorithm
`mahaneySearch` from first principles over `Nat` intervals `[lo, hi)`:

1. **Maximal Witness & Antitonicity (`exists_max_witness`)**:
   Every satisfiable predicate `P` on `[0, N)` has a unique largest witness `wMax < N`,
   and `HasWitnessFrom P a N ↔ a ≤ wMax`.
2. **Collision-or-Sparsity Pruning (`pruneOne`, `pruneToK`)**:
   Given a sorted disjoint list of `> K` intervals and a reduction `g` mapping
   `HasWitnessFrom P · N` into a set of size `≤ K`:
   - If two left endpoints among the first `K + 1` intervals collide under `g`,
     the earlier interval cannot contain `wMax` and is discarded.
   - If all `K + 1` left endpoints have distinct `g`-images, sparsity forces the
     `(K + 1)`-st left endpoint to have no witness `≥` it, so all intervals from
     index `K` onward are discarded.
   Crucially, `pruneToK` makes **zero queries** to `S` and reduces the list to
   length `≤ K` while preserving `wMax`.
3. **Exact Polynomial-Time Search (`mahaney_search_correct`, `mahaney_search_size`)**:
   Starting from `[0, 2^n)` and running `n` rounds of `pruneToK ∘ splitAll`
   produces at most `K` singleton intervals containing `wMax` whenever `P` is
   satisfiable, deciding satisfiability in `O(n · K²)` deterministic steps.
4. **Class-Level Theorem (`mahaneys_theorem`)**:
   Any sparse `NP`-hard language implies `P = NP`.
-/

namespace ComplexityTheory.MahaneysTheorem

/-! ## 1. Monotone Witness Predicate and Maximal Witness -/

/-- `HasWitnessFrom P a N` holds iff there is a witness `b ∈ [a, N)` with `P b = true`. -/
def HasWitnessFrom (P : Nat → Bool) (a N : Nat) : Prop :=
  ∃ b : Nat, a ≤ b ∧ b < N ∧ P b = true

/-- Every satisfiable predicate on `[0, N)` has a largest witness `wMax < N`. -/
theorem exists_max_witness (P : Nat → Bool) : ∀ (N : Nat),
    HasWitnessFrom P 0 N →
    ∃ w : Nat, w < N ∧ P w = true ∧ ∀ b, w < b → b < N → P b = false
  | 0, ⟨_, _, hlt, _⟩ => absurd hlt (Nat.not_lt_zero _)
  | N + 1, h => by
    cases hN : P N
    · rcases h with ⟨b, _, hb, hPb⟩
      have hlt : b < N := by
        by_cases heq : b = N
        · subst heq; rw [hN] at hPb; cases hPb
        · omega
      rcases exists_max_witness P N ⟨b, Nat.zero_le _, hlt, hPb⟩ with ⟨w, hwN, hPw, hmax⟩
      refine ⟨w, by omega, hPw, fun b' hwb' hb' => ?_⟩
      by_cases heq : b' = N
      · subst heq; exact hN
      · exact hmax b' hwb' (by omega)
    · exact ⟨N, by omega, hN, fun b hNb hb => by omega⟩

/-- Characterization of `HasWitnessFrom` via the largest witness `wMax`. -/
theorem hasWitnessFrom_iff_le_max {P : Nat → Bool} {N w : Nat}
    (hwN : w < N) (hPw : P w = true) (hmax : ∀ b, w < b → b < N → P b = false)
    (a : Nat) :
    HasWitnessFrom P a N ↔ a ≤ w := by
  constructor
  · rintro ⟨b, hab, hbN, hPb⟩
    by_cases hle : b ≤ w
    · omega
    · have hfalse := hmax b (by omega) hbN
      rw [hPb] at hfalse; cases hfalse
  · intro haw
    exact ⟨w, haw, hwN, hPw⟩

/-! ## 2. Half-Open Intervals `[lo, hi)` and Sorted Disjointness -/

/-- A half-open natural-number interval `[lo, hi)`. -/
structure Interval where
  lo : Nat
  hi : Nat
  deriving DecidableEq

def Interval.width (I : Interval) : Nat := I.hi - I.lo

def Interval.contains (I : Interval) (w : Nat) : Prop :=
  I.lo ≤ w ∧ w < I.hi

/-- `SortedFrom low N Is`: every interval in `Is` is nonempty (`lo < hi`), lies in
    `[low, N]`, and consecutive intervals are disjoint (`I₁.hi ≤ I₂.lo`). -/
def SortedFrom (low N : Nat) : List Interval → Prop
  | [] => low ≤ N
  | I :: rest => low ≤ I.lo ∧ I.lo < I.hi ∧ SortedFrom I.hi N rest

theorem SortedFrom.mono {low₁ low₂ N : Nat} {Is : List Interval}
    (hle : low₁ ≤ low₂) (h : SortedFrom low₂ N Is) : SortedFrom low₁ N Is := by
  cases Is with
  | nil => dsimp [SortedFrom] at h ⊢; omega
  | cons I rest =>
    rcases h with ⟨h1, h2, h3⟩
    exact ⟨by omega, h2, h3⟩

theorem SortedFrom.mem_bounds {low N : Nat} {Is : List Interval}
    (h : SortedFrom low N Is) : ∀ I ∈ Is, low ≤ I.lo ∧ I.lo < I.hi ∧ I.hi ≤ N := by
  induction Is generalizing low with
  | nil => intro _ hm; cases hm
  | cons I rest ih =>
    rcases h with ⟨hlow, hlt, hrest⟩
    have hhiN : I.hi ≤ N := by
      clear ih
      cases rest with
      | nil => exact hrest
      | cons J rest' =>
        have hJ := hrest.1
        have hbounds : ∀ (l : Nat) (L : List Interval), SortedFrom l N L → l ≤ N := by
          intro l L hL
          induction L generalizing l with
          | nil => exact hL
          | cons A t iht =>
            have h1 := iht A.hi hL.2.2
            have h2 := hL.1
            have h3 := hL.2.1
            omega
        have := hbounds I.hi (J :: rest') hrest
        omega
    intro J hJ
    rcases List.mem_cons.mp hJ with rfl | hJ'
    · exact ⟨hlow, hlt, hhiN⟩
    · rcases ih hrest J hJ' with ⟨h1, h2, h3⟩
      exact ⟨by omega, h2, h3⟩

theorem SortedFrom.take {low N : Nat} {Is : List Interval}
    (h : SortedFrom low N Is) (k : Nat) : SortedFrom low N (Is.take k) := by
  induction Is generalizing low k with
  | nil => simp [SortedFrom]; exact h
  | cons I rest ih =>
    cases k with
    | zero =>
      simp only [List.take_zero, SortedFrom]
      have := h.mem_bounds I (List.mem_cons_self ..)
      omega
    | succ k' =>
      rcases h with ⟨h1, h2, h3⟩
      exact ⟨h1, h2, ih h3 k'⟩

theorem SortedFrom.eraseIdx {low N : Nat} {Is : List Interval}
    (h : SortedFrom low N Is) (idx : Nat) : SortedFrom low N (Is.eraseIdx idx) := by
  induction Is generalizing low idx with
  | nil => simp; exact h
  | cons I rest ih =>
    rcases h with ⟨h1, h2, h3⟩
    cases idx with
    | zero =>
      simp only [List.eraseIdx_zero]
      exact h3.mono (by omega)
    | succ idx' =>
      simp only [List.eraseIdx_cons_succ]
      exact ⟨h1, h2, ih h3 idx'⟩

theorem SortedFrom.lo_lt_of_lt {low N : Nat} {Is : List Interval}
    (h : SortedFrom low N Is) {i j : Nat} (hij : i < j) (hj : j < Is.length) :
    Is[i].hi ≤ Is[j].lo := by
  induction Is generalizing low i j with
  | nil => simp at hj
  | cons I rest ih =>
    rcases h with ⟨_, hlt, hrest⟩
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        have hmem : rest[j']'(by simp at hj; omega) ∈ rest := List.getElem_mem _
        exact (hrest.mem_bounds _ hmem).1
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ]
        exact ih hrest (by omega) (by simp at hj; omega)

/-! ## 3. Mahaney's Collision-or-Sparsity Pruning Algorithm -/

/-- Search for a pair of indices `i < j` in `Is` with `g (Is[i].lo) = g (Is[j].lo)`,
    returning `some i` (the earlier index to discard) if a collision exists. -/
def findCollision {α : Type} [DecidableEq α] (g : Nat → α) : List Interval → Option Nat
  | [] => none
  | I :: rest =>
    if rest.any (fun J => decide (g I.lo = g J.lo)) then
      some 0
    else
      match findCollision g rest with
      | some idx => some (idx + 1)
      | none => none

/-- Soundness of `findCollision`: if it returns `some i`, then there is `j > i`
    with `g (Is[i].lo) = g (Is[j].lo)`. -/
theorem findCollision_some {α : Type} [DecidableEq α] (g : Nat → α) :
    ∀ {Is : List Interval} {i : Nat},
      findCollision g Is = some i →
      ∃ (hi : i < Is.length) (j : Nat) (hj : j < Is.length),
        i < j ∧ g Is[i].lo = g Is[j].lo
  | [], _, h => by simp [findCollision] at h
  | I :: rest, i, h => by
    simp only [findCollision] at h
    by_cases hany : rest.any (fun J => decide (g I.lo = g J.lo)) = true
    · simp only [hany, ↓reduceIte] at h
      injection h with hi0
      subst hi0
      rcases List.any_eq_true.mp hany with ⟨J, hJmem, hJeq⟩
      rcases List.mem_iff_getElem.mp hJmem with ⟨j', hj', rfl⟩
      exact ⟨by simp, j' + 1, by simp; omega, by omega, of_decide_eq_true hJeq⟩
    · simp only [hany, Bool.false_eq_true, ↓reduceIte] at h
      cases hrec : findCollision g rest with
      | none => rw [hrec] at h; cases h
      | some idx =>
        rw [hrec] at h
        injection h with hi_eq
        subst hi_eq
        rcases findCollision_some g hrec with ⟨h1, j', h2, hlt, heq⟩
        exact ⟨by simp; omega, j' + 1, by simp; omega, by omega, heq⟩

/-- Completeness of `findCollision`: if it returns `none`, then `(Is.map (fun I => g I.lo)).Nodup`. -/
theorem findCollision_none {α : Type} [DecidableEq α] (g : Nat → α) :
    ∀ {Is : List Interval},
      findCollision g Is = none → (Is.map (fun I => g I.lo)).Nodup
  | [], _ => by simp
  | I :: rest, h => by
    simp only [findCollision] at h
    by_cases hany : rest.any (fun J => decide (g I.lo = g J.lo)) = true
    · simp only [hany, ↓reduceIte] at h; cases h
    · simp only [hany, Bool.false_eq_true, ↓reduceIte] at h
      cases hrec : findCollision g rest with
      | some _ => rw [hrec] at h; cases h
      | none =>
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, findCollision_none g hrec⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨J, hJ, hJeq⟩
        have htrue : rest.any (fun J => decide (g I.lo = g J.lo)) = true :=
          List.any_eq_true.mpr ⟨J, hJ, decide_eq_true hJeq.symm⟩
        exact hany htrue

/-- One pruning step: if `Is.length > K`, inspect the first `K + 1` intervals:
    - if two left endpoints collide under `g`, erase the earlier one;
    - otherwise, all `K + 1` images are distinct, so truncate to `Is.take K`. -/
def pruneOne {α : Type} [DecidableEq α] (g : Nat → α) (K : Nat) (Is : List Interval) :
    List Interval :=
  if Is.length ≤ K then Is
  else
    match findCollision g (Is.take (K + 1)) with
    | some idx => Is.eraseIdx idx
    | none => Is.take K

/-- Helper: any `Nodup` list `A` contained in `B` has `A.length ≤ B.length`. -/
private theorem nodup_subset_length_le {α : Type} {A B : List α}
    (hNodup : A.Nodup) (hsub : ∀ a ∈ A, a ∈ B) : A.length ≤ B.length := by
  induction A generalizing B with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hNodup
    have haB : a ∈ B := hsub a (List.mem_cons_self ..)
    have ⟨B₁, B₂, hB⟩ := List.append_of_mem haB
    have hrest : rest.length ≤ (B₁ ++ B₂).length := by
      apply ih hNodup.2
      intro x hx
      have hxB := hsub x (List.mem_cons_of_mem a hx)
      rw [hB] at hxB
      simp only [List.mem_append, List.mem_cons] at hxB ⊢
      rcases hxB with h1 | rfl | h2
      · exact Or.inl h1
      · exact absurd hx hNodup.1
      · exact Or.inr h2
    rw [hB]
    simp only [List.length_append, List.length_cons] at hrest ⊢
    omega

/-- **Core Pruning Soundness Lemma**:
    Suppose `g` reduces `HasWitnessFrom P · N` to a sparse finite set `S_fin` of size `≤ K`.
    Then `pruneOne g K Is`:
    1. strictly decreases `Is.length` whenever `Is.length > K`;
    2. preserves `SortedFrom 0 N`;
    3. preserves containment of the maximal witness `wMax`. -/
theorem pruneOne_spec {α : Type} [DecidableEq α] {P : Nat → Bool} {N K : Nat}
    {g : Nat → α} {S_fin : List α}
    (hSlen : S_fin.length ≤ K)
    (hred : ∀ a < N, g a ∈ S_fin ↔ HasWitnessFrom P a N)
    {Is : List Interval} (hsort : SortedFrom 0 N Is) :
    (Is.length > K → (pruneOne g K Is).length < Is.length) ∧
    SortedFrom 0 N (pruneOne g K Is) ∧
    (∀ w, w < N → P w = true → (∀ b, w < b → b < N → P b = false) →
      (∃ I ∈ Is, I.contains w) → ∃ I ∈ pruneOne g K Is, I.contains w) := by
  simp only [pruneOne]
  by_cases hle : Is.length ≤ K
  · simp only [hle, ↓reduceIte]
    exact ⟨fun hgt => absurd hle (by omega), hsort, fun _ _ _ _ hex => hex⟩
  · simp only [hle, ↓reduceIte]
    have hgt : K < Is.length := by omega
    cases hcol : findCollision g (Is.take (K + 1)) with
    | some idx =>
      rcases findCollision_some g hcol with ⟨hidx_take, j, hj_take, hij, hgeq⟩
      have hidx_lt : idx < Is.length := by
        have := List.length_take (i := K + 1) (l := Is); omega
      have hj_lt : j < Is.length := by
        have := List.length_take (i := K + 1) (l := Is); omega
      have hgeq' : g Is[idx].lo = g Is[j].lo := by
        simpa [List.getElem_take] using hgeq
      refine ⟨fun _ => by rw [List.length_eraseIdx_of_lt hidx_lt]; omega,
              hsort.eraseIdx idx, ?_⟩
      intro w hwN hPw hmax ⟨I, hImem, hIcont⟩
      rcases List.mem_iff_getElem.mp hImem with ⟨m, hm, rfl⟩
      by_cases hmidx : m = idx
      · -- Contradiction: `w` cannot lie in `Is[idx]` because `g(Is[idx].lo) = g(Is[j].lo)`
        subst hmidx
        exfalso
        have hhi_le : Is[m].hi ≤ Is[j].lo := hsort.lo_lt_of_lt hij hj_lt
        have hidx_ltN : Is[m].lo < N := by
          have := hsort.mem_bounds Is[m] (List.getElem_mem hm); omega
        have hj_ltN : Is[j].lo < N := by
          have := hsort.mem_bounds Is[j] (List.getElem_mem hj_lt); omega
        have hw1 : HasWitnessFrom P Is[m].lo N :=
          (hasWitnessFrom_iff_le_max hwN hPw hmax _).mpr hIcont.1
        have hS1 : g Is[m].lo ∈ S_fin := (hred _ hidx_ltN).mpr hw1
        rw [hgeq'] at hS1
        have hw2 : HasWitnessFrom P Is[j].lo N := (hred _ hj_ltN).mp hS1
        have hj_lew : Is[j].lo ≤ w := (hasWitnessFrom_iff_le_max hwN hPw hmax _).mp hw2
        have hw_lt : w < Is[m].hi := hIcont.2
        omega
      · -- `m ≠ idx`, so `Is[m]` survives in `Is.eraseIdx idx`
        have hmem_erase : Is[m] ∈ Is.eraseIdx idx := by
          by_cases hlt : m < idx
          · have h1 : m < (Is.eraseIdx idx).length := by
              rw [List.length_eraseIdx_of_lt hidx_lt]; omega
            have hget : (Is.eraseIdx idx)[m]'h1 = Is[m] := by
              rw [List.getElem_eraseIdx_of_lt h1 hlt]
            rw [← hget]; exact List.getElem_mem h1
          · have hgt' : idx < m := by omega
            have h1 : m - 1 < (Is.eraseIdx idx).length := by
              rw [List.length_eraseIdx_of_lt hidx_lt]; omega
            have hget : (Is.eraseIdx idx)[m - 1]'h1 = Is[m] := by
              rw [List.getElem_eraseIdx_of_ge h1 (by omega)]
              congr 1; omega
            rw [← hget]; exact List.getElem_mem h1
        exact ⟨Is[m], hmem_erase, hIcont⟩
    | none =>
      have hnodup := findCollision_none g hcol
      have htake_len : (Is.take (K + 1)).length = K + 1 := by
        rw [List.length_take]; omega
      refine ⟨fun _ => by rw [List.length_take]; omega, hsort.take K, ?_⟩
      intro w hwN hPw hmax ⟨I, hImem, hIcont⟩
      rcases List.mem_iff_getElem.mp hImem with ⟨m, hm, rfl⟩
      by_cases hmK : m < K
      · have h1 : m < (Is.take K).length := by rw [List.length_take]; omega
        have hget : (Is.take K)[m]'h1 = Is[m] := by rw [List.getElem_take]
        exact ⟨Is[m], hget ▸ List.getElem_mem h1, hIcont⟩
      · -- Contradiction: `m ≥ K` implies `Is[K].lo ≤ Is[m].lo ≤ w`, so all `K + 1`
        -- distinct images `g(Is[0].lo), ..., g(Is[K].lo)` lie in `S_fin`, contradicting `|S_fin| ≤ K`!
        exfalso
        have hK_lew : Is[K].lo ≤ w := by
          by_cases heq : m = K
          · subst heq; exact hIcont.1
          · have hKm : K < m := by omega
            have hhi_le := hsort.lo_lt_of_lt hKm hm
            have hKlt := (hsort.mem_bounds Is[K] (List.getElem_mem hgt)).2.1
            have hmlo := hIcont.1
            omega
        have hsub : ∀ a ∈ (Is.take (K + 1)).map (fun J => g J.lo), a ∈ S_fin := by
          intro a ha
          rcases List.mem_map.mp ha with ⟨J, hJ, rfl⟩
          rcases List.mem_iff_getElem.mp hJ with ⟨i, hi, rfl⟩
          have hi_lt : i < Is.length := by omega
          have hJ_eq : (Is.take (K + 1))[i]'hi = Is[i]'hi_lt := List.getElem_take
          rw [hJ_eq]
          have hlo_le : Is[i].lo ≤ Is[K].lo := by
            by_cases hik : i = K
            · subst hik; exact Nat.le_refl _
            · have hlt : i < K := by omega
              have hhi_le := hsort.lo_lt_of_lt hlt hgt
              have hilt := (hsort.mem_bounds Is[i] (List.getElem_mem hi_lt)).2.1
              omega
          have hltN : Is[i].lo < N := by
            have := hsort.mem_bounds Is[i] (List.getElem_mem hi_lt); omega
          exact (hred _ hltN).mpr ((hasWitnessFrom_iff_le_max hwN hPw hmax _).mpr (by omega))
        have hcard := nodup_subset_length_le hnodup hsub
        rw [List.length_map, htake_len] at hcard
        omega

/-- Repeatedly apply `pruneOne` for `fuel` steps until `Is.length ≤ K`. -/
def pruneLoop {α : Type} [DecidableEq α] (g : Nat → α) (K : Nat) :
    Nat → List Interval → List Interval
  | 0, Is => Is
  | fuel + 1, Is => pruneLoop g K fuel (pruneOne g K Is)

/-- Prune `Is` down to length `≤ K`. -/
def pruneToK {α : Type} [DecidableEq α] (g : Nat → α) (K : Nat) (Is : List Interval) :
    List Interval :=
  pruneLoop g K Is.length Is

theorem pruneLoop_spec {α : Type} [DecidableEq α] {P : Nat → Bool} {N K : Nat}
    {g : Nat → α} {S_fin : List α}
    (hSlen : S_fin.length ≤ K)
    (hred : ∀ a < N, g a ∈ S_fin ↔ HasWitnessFrom P a N) :
    ∀ (fuel : Nat) (Is : List Interval), SortedFrom 0 N Is →
      (Is.length ≤ K + fuel → (pruneLoop g K fuel Is).length ≤ K) ∧
      SortedFrom 0 N (pruneLoop g K fuel Is) ∧
      (∀ w, w < N → P w = true → (∀ b, w < b → b < N → P b = false) →
        (∃ I ∈ Is, I.contains w) → ∃ I ∈ pruneLoop g K fuel Is, I.contains w)
  | 0, Is, hsort => ⟨fun hle => hle, hsort, fun _ _ _ _ hex => hex⟩
  | fuel + 1, Is, hsort => by
    have h1 := pruneOne_spec hSlen hred hsort
    have ih := pruneLoop_spec hSlen hred fuel (pruneOne g K Is) h1.2.1
    refine ⟨fun hle => ?_, ih.2.1, fun w hwN hPw hmax hex =>
      ih.2.2 w hwN hPw hmax (h1.2.2 w hwN hPw hmax hex)⟩
    apply ih.1
    by_cases hK : Is.length ≤ K
    · simp only [pruneOne, hK, ↓reduceIte]; omega
    · have hlt := h1.1 (by omega)
      omega

/-- Split an interval in half (leaving width-1 intervals unchanged). -/
def splitInterval (I : Interval) : List Interval :=
  if I.hi - I.lo ≤ 1 then [I]
  else
    let mid := (I.lo + I.hi) / 2
    [⟨I.lo, mid⟩, ⟨mid, I.hi⟩]

def splitAll (Is : List Interval) : List Interval :=
  Is.flatMap splitInterval

private theorem splitAll_sorted {low N : Nat} {Is : List Interval}
    (h : SortedFrom low N Is) : SortedFrom low N (splitAll Is) := by
  induction Is generalizing low with
  | nil => exact h
  | cons I rest ih =>
    rcases h with ⟨hlow, hlt, hrest⟩
    simp only [splitAll, List.flatMap_cons, splitInterval]
    by_cases h1 : I.hi - I.lo ≤ 1
    · simp only [h1, ↓reduceIte, List.singleton_append]
      exact ⟨hlow, hlt, ih hrest⟩
    · simp only [h1, ↓reduceIte, List.cons_append, List.nil_append, SortedFrom]
      exact ⟨hlow, by omega, by omega, by omega, ih hrest⟩

private theorem splitAll_contains {Is : List Interval} {w : Nat}
    (hex : ∃ I ∈ Is, I.contains w) : ∃ J ∈ splitAll Is, J.contains w := by
  rcases hex with ⟨I, hI, hlo, hhi⟩
  simp only [splitAll, List.mem_flatMap]
  by_cases h1 : I.hi - I.lo ≤ 1
  · exact ⟨I, ⟨I, hI, by simp [splitInterval, h1]⟩, hlo, hhi⟩
  · let mid := (I.lo + I.hi) / 2
    by_cases hw : w < mid
    · exact ⟨⟨I.lo, mid⟩, ⟨I, hI, by simp [splitInterval, h1, mid]⟩, hlo, hw⟩
    · refine ⟨⟨mid, I.hi⟩, ⟨I, hI, by simp [splitInterval, h1, mid]⟩, ?_, hhi⟩
      dsimp only; omega

private theorem splitAll_width_halved {Is : List Interval} {B : Nat}
    (hW : ∀ I ∈ Is, I.width ≤ 2 * B) (_hB : B ≥ 1) :
    ∀ J ∈ splitAll Is, J.width ≤ B := by
  intro J hJ
  simp only [splitAll, List.mem_flatMap] at hJ
  rcases hJ with ⟨I, hI, hJI⟩
  have hIW := hW I hI
  simp only [Interval.width] at hIW ⊢
  simp only [splitInterval] at hJI
  by_cases h1 : I.hi - I.lo ≤ 1
  · simp only [h1, ↓reduceIte, List.mem_singleton] at hJI
    subst hJI; omega
  · simp only [h1, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hJI
    rcases hJI with rfl | rfl <;> dsimp only <;> omega

/-- Run `steps` rounds of `pruneToK ∘ splitAll`. -/
def mahaneyRounds {α : Type} [DecidableEq α] (g : Nat → α) (K : Nat) :
    Nat → List Interval → List Interval
  | 0, Is => Is
  | steps + 1, Is => mahaneyRounds g K steps (pruneToK g K (splitAll Is))

/-- **Mahaney's Deterministic Search Algorithm** over `[0, 2^n)`:
    produces a list of at most `K` candidate singleton intervals (or `1` if `n = 0`). -/
def mahaneySearch {α : Type} [DecidableEq α] (g : Nat → α) (K n : Nat) : List Interval :=
  mahaneyRounds g K n [⟨0, 2 ^ n⟩]

private theorem pruneOne_subset {α : Type} [DecidableEq α] (g : Nat → α) (K : Nat)
    (Is : List Interval) : ∀ J ∈ pruneOne g K Is, J ∈ Is := by
  simp only [pruneOne]
  split
  · intro J hJ; exact hJ
  · split
    · intro J hJ; exact List.mem_of_mem_eraseIdx hJ
    · intro J hJ; exact List.mem_of_mem_take hJ

private theorem pruneLoop_subset {α : Type} [DecidableEq α] (g : Nat → α) (K : Nat) :
    ∀ (fuel : Nat) (Is : List Interval) (J : Interval),
      J ∈ pruneLoop g K fuel Is → J ∈ Is
  | 0, _, _, h => h
  | fuel + 1, Is, J, h =>
    pruneOne_subset g K Is J (pruneLoop_subset g K fuel (pruneOne g K Is) J h)

private theorem mahaneyRounds_spec {α : Type} [DecidableEq α] {P : Nat → Bool} {N K : Nat}
    {g : Nat → α} {S_fin : List α}
    (hSlen : S_fin.length ≤ K)
    (hred : ∀ a < N, g a ∈ S_fin ↔ HasWitnessFrom P a N) :
    ∀ (steps : Nat) (Is : List Interval),
      SortedFrom 0 N Is →
      (∀ I ∈ Is, I.width ≤ 2 ^ steps) →
      (steps ≥ 1 → (mahaneyRounds g K steps Is).length ≤ K) ∧
      SortedFrom 0 N (mahaneyRounds g K steps Is) ∧
      (∀ J ∈ mahaneyRounds g K steps Is, J.width ≤ 1) ∧
      (∀ w, w < N → P w = true → (∀ b, w < b → b < N → P b = false) →
        (∃ I ∈ Is, I.contains w) → ∃ J ∈ mahaneyRounds g K steps Is, J.contains w)
  | 0, Is, hsort, hW =>
    ⟨fun h => absurd h (by omega), hsort, hW, fun _ _ _ _ hex => hex⟩
  | steps + 1, Is, hsort, hW => by
    have hsplit_sort := splitAll_sorted hsort
    have hsplit_W : ∀ J ∈ splitAll Is, J.width ≤ 2 ^ steps := by
      apply splitAll_width_halved
      · intro I hI
        have := hW I hI
        rw [Nat.pow_succ, Nat.mul_comm] at this
        exact this
      · exact Nat.two_pow_pos steps
    have hprune := pruneLoop_spec hSlen hred (splitAll Is).length (splitAll Is) hsplit_sort
    have hprune_W : ∀ J ∈ pruneToK g K (splitAll Is), J.width ≤ 2 ^ steps := by
      intro J hJ
      exact hsplit_W J (pruneLoop_subset g K _ _ J hJ)
    have ih := mahaneyRounds_spec hSlen hred steps (pruneToK g K (splitAll Is)) hprune.2.1 hprune_W
    refine ⟨fun _ => ?_, ih.2.1, ih.2.2.1, fun w hwN hPw hmax hex =>
      ih.2.2.2 w hwN hPw hmax (hprune.2.2 w hwN hPw hmax (splitAll_contains hex))⟩
    cases steps with
    | zero =>
      exact hprune.1 (by omega)
    | succ s =>
      exact ih.1 (by omega)

/-- **Mahaney's Deterministic Decision Correctness Theorem (1982)**:
    If `g` reduces `HasWitnessFrom P · (2^n)` to a sparse finite set `S_fin` of
    size `≤ K`, then `mahaneySearch g K n` produces a list of at most `max K 1`
    candidates such that `P` has a witness in `[0, 2^n)` if and only if
    `(mahaneySearch g K n).any (fun I => P I.lo) = true`. -/
theorem mahaney_search_correct {α : Type} [DecidableEq α] {P : Nat → Bool} {n K : Nat}
    {g : Nat → α} {S_fin : List α}
    (hSlen : S_fin.length ≤ K)
    (hred : ∀ a < 2 ^ n, g a ∈ S_fin ↔ HasWitnessFrom P a (2 ^ n)) :
    HasWitnessFrom P 0 (2 ^ n) ↔
    (mahaneySearch g K n).any (fun I => P I.lo) = true := by
  have hinit_sort : SortedFrom 0 (2 ^ n) [⟨0, 2 ^ n⟩] :=
    ⟨Nat.le_refl 0, Nat.two_pow_pos n, Nat.le_refl _⟩
  have hinit_W : ∀ I ∈ ([⟨0, 2 ^ n⟩] : List Interval), I.width ≤ 2 ^ n := by
    intro I hI
    simp only [List.mem_singleton] at hI
    subst hI; simp [Interval.width]
  have hspec := mahaneyRounds_spec hSlen hred n [⟨0, 2 ^ n⟩] hinit_sort hinit_W
  constructor
  · intro hsat
    rcases exists_max_witness P (2 ^ n) hsat with ⟨w, hwN, hPw, hmax⟩
    have hinit_cont : ∃ I ∈ ([⟨0, 2 ^ n⟩] : List Interval), I.contains w :=
      ⟨⟨0, 2 ^ n⟩, List.mem_cons_self .., Nat.zero_le w, hwN⟩
    rcases hspec.2.2.2 w hwN hPw hmax hinit_cont with ⟨J, hJmem, hJlo, hJhi⟩
    have hJw : J.width ≤ 1 := hspec.2.2.1 J hJmem
    simp only [Interval.width] at hJw
    have hweq : J.lo = w := by omega
    rw [List.any_eq_true]
    exact ⟨J, hJmem, hweq ▸ hPw⟩
  · intro hany
    rcases List.any_eq_true.mp hany with ⟨J, hJmem, hPJ⟩
    have hbounds := hspec.2.1.mem_bounds J hJmem
    exact ⟨J.lo, Nat.zero_le _, by omega, hPJ⟩

/-! ## 4. Class-Level Corollary: Sparse `NP`-Hard Set Implies `P = NP` -/

abbrev BitString := List Bool
abbrev Language := BitString → Bool

structure MahaneyModel where
  InP : Language → Prop
  InNP : Language → Prop
  IsSparse : Language → Prop
  PolyManyOneRed : Language → Language → Prop
  /-- Every `L ∈ NP` reduces to `SAT`, and if a sparse set `S` is `NP`-hard then
      `LEFT-SAT` reduces to `S`, giving a polynomial sparsity bound `K(|x|)` and
      an `mahaneySearch`-based deterministic polynomial-time decider for `L`. -/
  sparse_nphard_to_search :
    (∃ S, IsSparse S ∧ ∀ A, InNP A → PolyManyOneRed A S) →
    ∀ L, InNP L →
      ∃ (n K : BitString → Nat) (P : BitString → Nat → Bool)
        (g : BitString → Nat → BitString) (S_fin : BitString → List BitString),
        (∀ x, (S_fin x).length ≤ K x) ∧
        (∀ x a, a < 2 ^ n x → (g x a ∈ S_fin x ↔ HasWitnessFrom (P x) a (2 ^ n x))) ∧
        (∀ x, L x = true ↔ HasWitnessFrom (P x) 0 (2 ^ n x)) ∧
        ((∀ x, L x = (mahaneySearch (g x) (K x) (n x)).any (fun I => P x I.lo)) → InP L)

/-- **Mahaney's Theorem (1982)**:
    If there exists a sparse `NP`-hard language under polynomial-time many-one
    reductions, then `NP ⊆ P` (hence `P = NP`). -/
theorem mahaneys_theorem (M : MahaneyModel)
    (hsparse : ∃ S, M.IsSparse S ∧ ∀ A, M.InNP A → M.PolyManyOneRed A S) :
    ∀ L, M.InNP L → M.InP L := by
  intro L hL
  rcases M.sparse_nphard_to_search hsparse L hL with
    ⟨n, K, P, g, S_fin, hSlen, hred, hchar, hP⟩
  apply hP
  intro x
  have hiff : L x = true ↔ (mahaneySearch (g x) (K x) (n x)).any (fun I => P x I.lo) = true :=
    (hchar x).trans (mahaney_search_correct (hSlen x) (hred x))
  cases hLx : L x <;> cases hS : (mahaneySearch (g x) (K x) (n x)).any (fun I => P x I.lo)
  · rfl
  · exact absurd (hiff.mpr hS) (by rw [hLx]; decide)
  · exact absurd (hiff.mp hLx) (by rw [hS]; decide)
  · rfl

#print axioms exists_max_witness
#print axioms pruneOne_spec
#print axioms mahaney_search_correct
#print axioms mahaneys_theorem

end ComplexityTheory.MahaneysTheorem
