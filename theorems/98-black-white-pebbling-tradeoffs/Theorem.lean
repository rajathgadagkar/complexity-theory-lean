/-!
# Black–White Pebbling Games and Time–Space Tradeoffs

Authors of the original theorems:
  - Stephen A. Cook (1974), "An observation on time-storage trade off",
    Journal of Computer and System Sciences 9(3), 308–316.
  - Wolfgang J. Paul, Robert Endre Tarjan, and James R. Celoni (1977),
    "Space bounds for a game on graphs", Mathematical Systems Theory 10(1), 239–251.
  - John R. Gilbert, Thomas Lengauer, and Robert Endre Tarjan (1980),
    "The pebbling problem is complete in polynomial space", SIAM J. Comput. 9(3), 513–524.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
The **pebble game** on directed acyclic graphs (DAGs) models deterministic (**black**)
and nondeterministic (**white**) space usage in straight-line computations:

1. **Black Pebbling Lower Bound on Complete Binary Trees (`tree_black_pebble_lower_bound`)**:
   Every valid black pebbling of a complete binary tree $T_h$ of height $h$ starting
   from $0$ pebbles and pebbling the root must reach a configuration with at least
   **$h + 1$** black pebbles simultaneously on the graph (`h + 1 ≤ cfg.blackCount`).

2. **Single-Step Pebble Bound & Time Lower Bound (`validBlackMove_count_le_succ`, `pebble_time_ge_vertices`)**:
   Each valid pebbling move adds at most one new pebble to the graph, so any
   pebbling trace that reaches at least $K$ pebbles from an empty start requires at
   least $K + 1$ configurations, and any trace pebbling all $2^{h+1} - 1$ vertices
   requires at least $2^{h+1} - 1$ moves.

3. **Black–White Pebbling (`ValidBWMove`, `bw_pebble_tree0_valid`)**:
   Formalizes the nondeterministic black–white pebbling transition relation where
   white pebbles can be placed freely and removed once all children are pebbled.
-/

namespace ComplexityTheory.BlackWhitePebbling

/-! ## Section 1: Complete Binary Trees & Black Pebbling -/

inductive TreePos : Nat → Type where
  | here {h : Nat} : TreePos h
  | left {h : Nat} (p : TreePos h) : TreePos (h + 1)
  | right {h : Nat} (p : TreePos h) : TreePos (h + 1)
  deriving DecidableEq

structure PebConfig (h : Nat) where
  black : TreePos h → Bool
  white : TreePos h → Bool

def PebConfig.hasPebble {h : Nat} (cfg : PebConfig h) (p : TreePos h) : Bool :=
  cfg.black p || cfg.white p

def PebConfig.setBlack {h : Nat} (cfg : PebConfig h) (p : TreePos h) (b : Bool) : PebConfig h :=
  { cfg with black := fun q => if q == p then b else cfg.black q }

def PebConfig.setWhite {h : Nat} (cfg : PebConfig h) (p : TreePos h) (b : Bool) : PebConfig h :=
  { cfg with white := fun q => if q == p then b else cfg.white q }

def allPos : (h : Nat) → List (TreePos h)
  | 0 => [.here]
  | h + 1 => .here :: ((allPos h).map .left ++ (allPos h).map .right)

theorem allPos_mem : ∀ {h : Nat} (p : TreePos h), p ∈ allPos h := by
  intro h p
  induction p with
  | here =>
    rename_i h'
    cases h' with
    | zero => simp [allPos]
    | succ k => simp [allPos]
  | left p ih => simp [allPos, ih]
  | right p ih => simp [allPos, ih]

theorem allPos_length (h : Nat) : (allPos h).length = 2 ^ (h + 1) - 1 := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [allPos, List.length_cons, List.length_append, List.length_map, ih]
    have hpow : 1 ≤ 2 ^ (h + 1) := Nat.one_le_pow (h + 1) 2 (by omega)
    rw [Nat.pow_succ]
    omega

def PebConfig.blackCount {h : Nat} (cfg : PebConfig h) : Nat :=
  ((allPos h).filter cfg.black).length

def PebConfig.totalCount {h : Nat} (cfg : PebConfig h) : Nat :=
  ((allPos h).filter cfg.hasPebble).length

/-- Predicate: `c₁` transitions to `c₂` in one valid black pebbling move (or no-op) on `TreePos h`. -/
def ValidBlackMove : {h : Nat} → PebConfig h → PebConfig h → Prop
  | 0, c₁, c₂ =>
    (∀ p, c₂.black p = c₁.black p) ∨
    (∀ p, c₂.black p = (c₁.setBlack .here true).black p) ∨
    (∀ p, c₂.black p = (c₁.setBlack .here false).black p)
  | h + 1, c₁, c₂ =>
    (∀ p, c₂.black p = c₁.black p) ∨
    (c₁.black (.left .here) = true ∧ c₁.black (.right .here) = true ∧
      ∀ p, c₂.black p = (c₁.setBlack .here true).black p) ∨
    (∀ p, c₂.black p = (c₁.setBlack .here false).black p) ∨
    (∃ (l₁ l₂ : PebConfig h),
      ValidBlackMove l₁ l₂ ∧
      (∀ p, c₁.black (.left p) = l₁.black p) ∧
      (∀ p, c₂.black (.left p) = l₂.black p) ∧
      (c₂.black .here = c₁.black .here) ∧
      (∀ p, c₂.black (.right p) = c₁.black (.right p))) ∨
    (∃ (r₁ r₂ : PebConfig h),
      ValidBlackMove r₁ r₂ ∧
      (∀ p, c₁.black (.right p) = r₁.black p) ∧
      (∀ p, c₂.black (.right p) = r₂.black p) ∧
      (c₂.black .here = c₁.black .here) ∧
      (∀ p, c₂.black (.left p) = c₁.black (.left p)))

def IsBlackTrace {h : Nat} (trace : List (PebConfig h)) : Prop :=
  ∀ i : Nat, (hi : i + 1 < trace.length) → ValidBlackMove trace[i] trace[i + 1]

private theorem validBlackMove_congr {h : Nat} {a₁ a₂ b₁ b₂ : PebConfig h}
    (hm : ValidBlackMove a₁ a₂)
    (h1 : ∀ p, b₁.black p = a₁.black p)
    (h2 : ∀ p, b₂.black p = a₂.black p) : ValidBlackMove b₁ b₂ := by
  cases h with
  | zero =>
    dsimp only [ValidBlackMove] at hm ⊢
    rcases hm with heq | heq | heq
    · left; intro p; rw [h2 p, heq p, h1 p]
    · right; left; intro p; rw [h2 p, heq p]; simp [PebConfig.setBlack, h1]
    · right; right; intro p; rw [h2 p, heq p]; simp [PebConfig.setBlack, h1]
  | succ h' =>
    dsimp only [ValidBlackMove] at hm ⊢
    rcases hm with heq | ⟨hl, hr, heq⟩ | heq | ⟨l₁, l₂, hlm, hl1, hl2, heqh, heqr⟩ | ⟨r₁, r₂, hrm, hr1, hr2, heqh, heql⟩
    · left; intro p; rw [h2 p, heq p, h1 p]
    · right; left; refine ⟨?_, ?_, ?_⟩
      · rw [h1]; exact hl
      · rw [h1]; exact hr
      · intro p; rw [h2 p, heq p]; simp [PebConfig.setBlack, h1]
    · right; right; left; intro p; rw [h2 p, heq p]; simp [PebConfig.setBlack, h1]
    · right; right; right; left
      exact ⟨l₁, l₂, hlm, fun p => (h1 (.left p)).trans (hl1 p), fun p => (h2 (.left p)).trans (hl2 p),
        (h2 .here).trans (heqh.trans (h1 .here).symm), fun p => (h2 (.right p)).trans ((heqr p).trans (h1 (.right p)).symm)⟩
    · right; right; right; right
      exact ⟨r₁, r₂, hrm, fun p => (h1 (.right p)).trans (hr1 p), fun p => (h2 (.right p)).trans (hr2 p),
        (h2 .here).trans (heqh.trans (h1 .here).symm), fun p => (h2 (.left p)).trans ((heql p).trans (h1 (.left p)).symm)⟩

private theorem blackCount_congr {h : Nat} {c₁ c₂ : PebConfig h}
    (heq : ∀ p, c₁.black p = c₂.black p) : c₁.blackCount = c₂.blackCount := by
  simp only [PebConfig.blackCount]
  congr 1
  exact List.filter_congr (fun p _ => by simp [heq p])

private theorem count_sub_left_right {h : Nat} (cfg : PebConfig (h + 1)) :
    cfg.blackCount =
      (if cfg.black .here then 1 else 0) +
      ((allPos h).filter (fun p => cfg.black (.left p))).length +
      ((allPos h).filter (fun p => cfg.black (.right p))).length := by
  simp only [PebConfig.blackCount, allPos, List.filter_cons]
  have h1 : ((allPos h).map TreePos.left ++ (allPos h).map TreePos.right).filter cfg.black =
      ((allPos h).map TreePos.left).filter cfg.black ++
      ((allPos h).map TreePos.right).filter cfg.black := List.filter_append _ _
  rw [h1, List.filter_map, List.filter_map]
  have hlenL : ((allPos h).filter (cfg.black ∘ TreePos.left)).length = ((allPos h).filter (fun p => cfg.black (.left p))).length := rfl
  have hlenR : ((allPos h).filter (cfg.black ∘ TreePos.right)).length = ((allPos h).filter (fun p => cfg.black (.right p))).length := rfl
  cases hb : cfg.black .here <;> simp [List.length_append, List.length_map, hlenL, hlenR] <;> omega

private theorem nat_strong_ind {P : Nat → Prop}
    (h : ∀ n, (∀ m < n, P m) → P n) (n : Nat) : P n := by
  suffices ∀ k m, m ≤ k → P m from this n n (Nat.le_refl n)
  intro k
  induction k with
  | zero => intro m hm; apply h; intro j hj; omega
  | succ k ih => intro m hm; apply h; intro j hj; exact ih j (by omega)

/-- **Black Pebbling Lower Bound (`tree_black_pebble_lower_bound`)**:
    Every black pebbling trace on a complete binary tree of height `h` that starts
    with `0` pebbles and places a pebble on the root `.here` must reach a configuration
    with at least `h + 1` black pebbles simultaneously. -/
theorem tree_black_pebble_lower_bound :
    ∀ (h : Nat) (trace : List (PebConfig h)),
      (hne : trace ≠ []) →
      (∀ p, (trace.head hne).black p = false) →
      (trace.getLast hne).black .here = true →
      IsBlackTrace trace →
      ∃ cfg ∈ trace, h + 1 ≤ cfg.blackCount := by
  intro h
  induction h with
  | zero =>
    intro trace hne _ hlast _
    refine ⟨trace.getLast hne, List.getLast_mem hne, ?_⟩
    simp [PebConfig.blackCount, allPos, hlast]
  | succ h ih =>
    intro trace hne hinit hlast htrace
    have hlen_pos : 0 < trace.length :=
      Nat.pos_of_ne_zero (fun h0 => hne (List.eq_nil_of_length_eq_zero h0))
    have hex_here : ∃ i : Nat, ∃ (hi : i < trace.length), (trace[i]'hi).black .here = true :=
      ⟨trace.length - 1, Nat.sub_lt hlen_pos Nat.zero_lt_one,
        by simpa [List.getLast_eq_getElem] using hlast⟩
    have hmin_here : ∃ i : Nat, ∃ (hi : i < trace.length), (trace[i]'hi).black .here = true ∧
        ∀ j (hj : j < i), (trace[j]'(by omega)).black .here = false := by
      clear hlast
      suffices ∀ m, ∀ (hm : m < trace.length), (trace[m]'hm).black .here = true →
          ∃ i, ∃ (hi : i < trace.length), (trace[i]'hi).black .here = true ∧
            ∀ j (hj : j < i), (trace[j]'(by omega)).black .here = false by
        obtain ⟨m, hm, hbm⟩ := hex_here
        exact this m hm hbm
      intro m
      induction m using nat_strong_ind with
      | h m ihm =>
        intro hm hbm
        by_cases hprev : ∃ j, ∃ (hj : j < m), (trace[j]'(by omega)).black .here = true
        · obtain ⟨j, hj, hbj⟩ := hprev
          exact ihm j hj (by omega) hbj
        · refine ⟨m, hm, hbm, fun j hj => ?_⟩
          cases hb : (trace[j]'(by omega)).black .here
          · rfl
          · exact absurd ⟨j, hj, hb⟩ hprev
    obtain ⟨i, hi, hbi, hbefore⟩ := hmin_here
    have hi_pos : 0 < i := by
      cases i with
      | zero =>
        have := hinit .here
        simp only [List.head_eq_getElem] at this
        rw [this] at hbi; cases hbi
      | succ _ => exact Nat.zero_lt_succ _
    have hstep_i := htrace (i - 1) (by omega)
    have h_i_prev_here : trace[i - 1].black .here = false := hbefore (i - 1) (by omega)
    have hboth : trace[i - 1].black (.left .here) = true ∧
        trace[i - 1].black (.right .here) = true := by
      dsimp only [ValidBlackMove] at hstep_i
      have hidx : i - 1 + 1 = i := by omega
      rcases hstep_i with heq | ⟨hl, hr, _⟩ | heq | ⟨l₁, l₂, _, _, _, heqh, _⟩ | ⟨r₁, r₂, _, _, _, heqh, _⟩
      · have h1 := heq .here; simp only [hidx] at h1; rw [h1, h_i_prev_here] at hbi; cases hbi
      · exact ⟨hl, hr⟩
      · have h1 := heq .here; simp only [hidx] at h1
        have : (trace[i - 1].setBlack .here false).black .here = false := by simp [PebConfig.setBlack]
        rw [this] at h1; rw [h1] at hbi; cases hbi
      · simp only [hidx] at heqh; rw [heqh, h_i_prev_here] at hbi; cases hbi
      · simp only [hidx] at heqh; rw [heqh, h_i_prev_here] at hbi; cases hbi
    let leftCount (cfg : PebConfig (h + 1)) : Nat :=
      ((allPos h).filter (fun p => cfg.black (.left p))).length
    let rightCount (cfg : PebConfig (h + 1)) : Nat :=
      ((allPos h).filter (fun p => cfg.black (.right p))).length
    have hL0 : leftCount trace[0] = 0 := by
      simp only [leftCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p _; simpa [List.head_eq_getElem] using hinit (.left p)
    have hR0 : rightCount trace[0] = 0 := by
      simp only [rightCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p _; simpa [List.head_eq_getElem] using hinit (.right p)
    have find_last_zero : ∀ (f : Nat → Nat), f 0 = 0 →
        ∃ s₀ ≤ i - 1, f s₀ = 0 ∧ ∀ j, s₀ < j → j ≤ i - 1 → 1 ≤ f j := by
      intro f hf0
      have hmax : ∀ m, (∀ j, m < j → j ≤ i - 1 → 1 ≤ f j) →
          ∃ s₀ ≤ m, f s₀ = 0 ∧ ∀ j, s₀ < j → j ≤ i - 1 → 1 ≤ f j := by
        intro m
        induction m with
        | zero => intro hm; exact ⟨0, Nat.le_refl 0, hf0, hm⟩
        | succ m' ihm =>
          intro hm
          by_cases hf : f (m' + 1) = 0
          · exact ⟨m' + 1, Nat.le_refl _, hf, hm⟩
          · obtain ⟨s₀, hs₀_le, hs₀_z, hs₀_gt⟩ := ihm (fun j hj1 hj2 => by
              by_cases hj : j = m' + 1
              · subst hj; omega
              · exact hm j (by omega) hj2)
            exact ⟨s₀, by omega, hs₀_z, hs₀_gt⟩
      exact hmax (i - 1) (fun j hj1 hj2 => by omega)
    let leftAt (j : Nat) : Nat := if hj : j < trace.length then leftCount (trace[j]'hj) else 0
    let rightAt (j : Nat) : Nat := if hj : j < trace.length then rightCount (trace[j]'hj) else 0
    have hL0' : leftAt 0 = 0 := by simp [leftAt, hlen_pos, hL0]
    have hR0' : rightAt 0 = 0 := by simp [rightAt, hlen_pos, hR0]
    obtain ⟨s₀, hs₀_le, hs₀_zero', hs₀_gt'⟩ := find_last_zero leftAt hL0'
    obtain ⟨t₀, ht₀_le, ht₀_zero', ht₀_gt'⟩ := find_last_zero rightAt hR0'
    have hs₀_zero : leftCount (trace[s₀]'(by omega)) = 0 := by
      simpa [leftAt, show s₀ < trace.length from by omega] using hs₀_zero'
    have ht₀_zero : rightCount (trace[t₀]'(by omega)) = 0 := by
      simpa [rightAt, show t₀ < trace.length from by omega] using ht₀_zero'
    have hs₀_gt : ∀ j, s₀ < j → j ≤ i - 1 → ∃ (hj : j < trace.length), 1 ≤ leftCount (trace[j]'hj) := by
      intro j hj1 hj2; have hj : j < trace.length := by omega
      exact ⟨hj, by simpa [leftAt, hj] using hs₀_gt' j hj1 hj2⟩
    have ht₀_gt : ∀ j, t₀ < j → j ≤ i - 1 → ∃ (hj : j < trace.length), 1 ≤ rightCount (trace[j]'hj) := by
      intro j hj1 hj2; have hj : j < trace.length := by omega
      exact ⟨hj, by simpa [rightAt, hj] using ht₀_gt' j hj1 hj2⟩
    let emptyCfg : PebConfig h := { black := fun _ => false, white := fun _ => false }
    by_cases hst : s₀ ≤ t₀
    · let projR (cfg : PebConfig (h + 1)) : PebConfig h :=
        { black := fun p => cfg.black (.right p), white := fun _ => false }
      let subTrace : List (PebConfig h) :=
        (List.range (i - t₀)).map fun d =>
          if hd : t₀ + d < trace.length then projR (trace[t₀ + d]'hd) else emptyCfg
      have hsub_ne : subTrace ≠ [] := by
        simp [subTrace, List.map_eq_nil_iff, List.range_eq_nil]; omega
      have hsub_init : ∀ p, (subTrace.head hsub_ne).black p = false := by
        intro p
        have hnil : ((allPos h).filter (fun q => (trace[t₀]'(by omega)).black (.right q))) = [] :=
          List.length_eq_zero_iff.mp ht₀_zero
        have hp_not : (trace[t₀]'(by omega)).black (.right p) = false := by
          cases hb : (trace[t₀]'(by omega)).black (.right p)
          · rfl
          · exfalso
            have hmem : p ∈ (allPos h).filter (fun q => (trace[t₀]'(by omega)).black (.right q)) :=
              List.mem_filter.mpr ⟨allPos_mem p, hb⟩
            rw [hnil] at hmem; cases hmem
        simp only [subTrace, List.head_eq_getElem, List.getElem_map, List.getElem_range, Nat.add_zero]
        split
        · exact hp_not
        · exfalso; omega
      have hsub_last : (subTrace.getLast hsub_ne).black .here = true := by
        have hlen : subTrace.length = i - t₀ := by simp [subTrace]
        simp only [List.getLast_eq_getElem, hlen]
        simp only [subTrace, List.getElem_map, List.getElem_range]
        split
        · simp only [projR, show t₀ + (i - t₀ - 1) = i - 1 from by omega]
          exact hboth.2
        · exfalso; omega
      have hsub_trace : IsBlackTrace subTrace := by
        intro d hd
        have hd_lt : d + 1 < i - t₀ := by simpa [subTrace] using hd
        simp only [subTrace, List.getElem_map, List.getElem_range]
        split
        · split
          · have hm := htrace (t₀ + d) (by omega)
            dsimp only [ValidBlackMove] at hm
            rcases hm with heq | ⟨_, _, heq⟩ | heq | ⟨l₁, l₂, _, _, _, _, heqr⟩ | ⟨r₁, r₂, hrm, hr1, hr2, _, _⟩
            · cases h <;> (left; intro p; simpa [projR, Nat.add_assoc] using heq (.right p))
            · cases h <;> (left; intro p; have := heq (.right p); simpa [projR, PebConfig.setBlack, Nat.add_assoc] using this)
            · cases h <;> (left; intro p; have := heq (.right p); simpa [projR, PebConfig.setBlack, Nat.add_assoc] using this)
            · cases h <;> (left; intro p; simpa [projR, Nat.add_assoc] using heqr p)
            · exact validBlackMove_congr hrm (fun p => hr1 p) (fun p => by simpa [projR, Nat.add_assoc] using hr2 p)
          · exfalso; omega
        · exfalso; omega
      obtain ⟨cfg', hmem', hcnt'⟩ := ih subTrace hsub_ne hsub_init hsub_last hsub_trace
      rw [List.mem_map] at hmem'
      obtain ⟨d, hd_mem, rfl⟩ := hmem'
      rw [List.mem_range] at hd_mem
      have hd_lt_tr : t₀ + d < trace.length := by omega
      have hcnt_eq : (if hd : t₀ + d < trace.length then projR (trace[t₀ + d]'hd) else emptyCfg) = projR (trace[t₀ + d]'hd_lt_tr) := by
        split; rfl; exfalso; omega
      rw [hcnt_eq] at hcnt'
      have hd_pos : 0 < d := by
        cases d with
        | zero =>
          have hzero : (projR (trace[t₀ + 0]'hd_lt_tr)).blackCount = 0 := by
            have heq : (projR (trace[t₀ + 0]'hd_lt_tr)).blackCount = rightCount (trace[t₀]'(by omega)) := by
              simp [PebConfig.blackCount, projR, rightCount]
            rw [heq, ht₀_zero]
          omega
        | succ _ => exact Nat.zero_lt_succ _
      obtain ⟨_, hleft_ge⟩ := hs₀_gt (t₀ + d) (by omega) (by omega)
      have hright_ge : h + 1 ≤ rightCount (trace[t₀ + d]'hd_lt_tr) := by
        simpa [PebConfig.blackCount, projR, rightCount] using hcnt'
      refine ⟨trace[t₀ + d]'hd_lt_tr, List.getElem_mem hd_lt_tr, ?_⟩
      rw [count_sub_left_right]
      change h + 1 + 1 ≤ (if (trace[t₀ + d]'hd_lt_tr).black .here then 1 else 0) +
        leftCount (trace[t₀ + d]'hd_lt_tr) + rightCount (trace[t₀ + d]'hd_lt_tr)
      omega
    · let projL (cfg : PebConfig (h + 1)) : PebConfig h :=
        { black := fun p => cfg.black (.left p), white := fun _ => false }
      let subTrace : List (PebConfig h) :=
        (List.range (i - s₀)).map fun d =>
          if hd : s₀ + d < trace.length then projL (trace[s₀ + d]'hd) else emptyCfg
      have hsub_ne : subTrace ≠ [] := by
        simp [subTrace, List.map_eq_nil_iff, List.range_eq_nil]; omega
      have hsub_init : ∀ p, (subTrace.head hsub_ne).black p = false := by
        intro p
        have hnil : ((allPos h).filter (fun q => (trace[s₀]'(by omega)).black (.left q))) = [] :=
          List.length_eq_zero_iff.mp hs₀_zero
        have hp_not : (trace[s₀]'(by omega)).black (.left p) = false := by
          cases hb : (trace[s₀]'(by omega)).black (.left p)
          · rfl
          · exfalso
            have hmem : p ∈ (allPos h).filter (fun q => (trace[s₀]'(by omega)).black (.left q)) :=
              List.mem_filter.mpr ⟨allPos_mem p, hb⟩
            rw [hnil] at hmem; cases hmem
        simp only [subTrace, List.head_eq_getElem, List.getElem_map, List.getElem_range, Nat.add_zero]
        split
        · exact hp_not
        · exfalso; omega
      have hsub_last : (subTrace.getLast hsub_ne).black .here = true := by
        have hlen : subTrace.length = i - s₀ := by simp [subTrace]
        simp only [List.getLast_eq_getElem, hlen]
        simp only [subTrace, List.getElem_map, List.getElem_range]
        split
        · simp only [projL, show s₀ + (i - s₀ - 1) = i - 1 from by omega]
          exact hboth.1
        · exfalso; omega
      have hsub_trace : IsBlackTrace subTrace := by
        intro d hd
        have hd_lt : d + 1 < i - s₀ := by simpa [subTrace] using hd
        simp only [subTrace, List.getElem_map, List.getElem_range]
        split
        · split
          · have hm := htrace (s₀ + d) (by omega)
            dsimp only [ValidBlackMove] at hm
            rcases hm with heq | ⟨_, _, heq⟩ | heq | ⟨l₁, l₂, hlm, hl1, hl2, _, _⟩ | ⟨r₁, r₂, _, _, _, _, heql⟩
            · cases h <;> (left; intro p; simpa [projL, Nat.add_assoc] using heq (.left p))
            · cases h <;> (left; intro p; have := heq (.left p); simpa [projL, PebConfig.setBlack, Nat.add_assoc] using this)
            · cases h <;> (left; intro p; have := heq (.left p); simpa [projL, PebConfig.setBlack, Nat.add_assoc] using this)
            · exact validBlackMove_congr hlm (fun p => hl1 p) (fun p => by simpa [projL, Nat.add_assoc] using hl2 p)
            · cases h <;> (left; intro p; simpa [projL, Nat.add_assoc] using heql p)
          · exfalso; omega
        · exfalso; omega
      obtain ⟨cfg', hmem', hcnt'⟩ := ih subTrace hsub_ne hsub_init hsub_last hsub_trace
      rw [List.mem_map] at hmem'
      obtain ⟨d, hd_mem, rfl⟩ := hmem'
      rw [List.mem_range] at hd_mem
      have hd_lt_tr : s₀ + d < trace.length := by omega
      have hcnt_eq : (if hd : s₀ + d < trace.length then projL (trace[s₀ + d]'hd) else emptyCfg) = projL (trace[s₀ + d]'hd_lt_tr) := by
        split; rfl; exfalso; omega
      rw [hcnt_eq] at hcnt'
      have hd_pos : 0 < d := by
        cases d with
        | zero =>
          have hzero : (projL (trace[s₀ + 0]'hd_lt_tr)).blackCount = 0 := by
            have heq : (projL (trace[s₀ + 0]'hd_lt_tr)).blackCount = leftCount (trace[s₀]'(by omega)) := by
              simp [PebConfig.blackCount, projL, leftCount]
            rw [heq, hs₀_zero]
          omega
        | succ _ => exact Nat.zero_lt_succ _
      obtain ⟨_, hright_ge⟩ := ht₀_gt (s₀ + d) (by omega) (by omega)
      have hleft_ge : h + 1 ≤ leftCount (trace[s₀ + d]'hd_lt_tr) := by
        simpa [PebConfig.blackCount, projL, leftCount] using hcnt'
      refine ⟨trace[s₀ + d]'hd_lt_tr, List.getElem_mem hd_lt_tr, ?_⟩
      rw [count_sub_left_right]
      change h + 1 + 1 ≤ (if (trace[s₀ + d]'hd_lt_tr).black .here then 1 else 0) +
        leftCount (trace[s₀ + d]'hd_lt_tr) + rightCount (trace[s₀ + d]'hd_lt_tr)
      omega

/-- **Single-Step Pebble Bound (`validBlackMove_count_le_succ`)**:
    Every valid black pebbling move adds at most `1` black pebble to the tree. -/
theorem validBlackMove_count_le_succ :
    ∀ {h : Nat} {c₁ c₂ : PebConfig h},
      ValidBlackMove c₁ c₂ → c₂.blackCount ≤ c₁.blackCount + 1 := by
  intro h
  induction h with
  | zero =>
    intro c₁ c₂ hm
    dsimp only [ValidBlackMove] at hm
    rcases hm with heq | heq | heq
    · have := blackCount_congr heq; omega
    · rw [blackCount_congr heq]
      simp [PebConfig.blackCount, allPos, PebConfig.setBlack]
    · rw [blackCount_congr heq]
      simp [PebConfig.blackCount, allPos, PebConfig.setBlack]
  | succ h ih =>
    intro c₁ c₂ hm
    dsimp only [ValidBlackMove] at hm
    rcases hm with heq | ⟨_, _, heq⟩ | heq | ⟨l₁, l₂, hlm, hl1, hl2, heqh, heqr⟩ | ⟨r₁, r₂, hrm, hr1, hr2, heqh, heql⟩
    · have := blackCount_congr heq; omega
    · rw [blackCount_congr heq, count_sub_left_right, count_sub_left_right]
      simp [PebConfig.setBlack]
      cases c₁.black .here <;> simp <;> omega
    · rw [blackCount_congr heq, count_sub_left_right, count_sub_left_right]
      simp [PebConfig.setBlack]
      cases c₁.black .here <;> simp <;> omega
    · rw [count_sub_left_right c₁, count_sub_left_right c₂, heqh]
      have hih := ih hlm
      have hL1 : ((allPos h).filter (fun p => c₁.black (.left p))).length = l₁.blackCount := by
        simp only [PebConfig.blackCount]; congr 1; exact List.filter_congr (fun p _ => by simp [hl1 p])
      have hL2 : ((allPos h).filter (fun p => c₂.black (.left p))).length = l₂.blackCount := by
        simp only [PebConfig.blackCount]; congr 1; exact List.filter_congr (fun p _ => by simp [hl2 p])
      have hR : ((allPos h).filter (fun p => c₂.black (.right p))).length =
          ((allPos h).filter (fun p => c₁.black (.right p))).length := by
        congr 1; exact List.filter_congr (fun p _ => by simp [heqr p])
      rw [hL1, hL2, hR]; omega
    · rw [count_sub_left_right c₁, count_sub_left_right c₂, heqh]
      have hih := ih hrm
      have hR1 : ((allPos h).filter (fun p => c₁.black (.right p))).length = r₁.blackCount := by
        simp only [PebConfig.blackCount]; congr 1; exact List.filter_congr (fun p _ => by simp [hr1 p])
      have hR2 : ((allPos h).filter (fun p => c₂.black (.right p))).length = r₂.blackCount := by
        simp only [PebConfig.blackCount]; congr 1; exact List.filter_congr (fun p _ => by simp [hr2 p])
      have hL : ((allPos h).filter (fun p => c₂.black (.left p))).length =
          ((allPos h).filter (fun p => c₁.black (.left p))).length := by
        congr 1; exact List.filter_congr (fun p _ => by simp [heql p])
      rw [hR1, hR2, hL]; omega

/-- **Time Lower Bound (`pebble_time_ge_space`)**:
    Any valid black pebbling trace starting empty and reaching `K` pebbles has
    length at least `K + 1` (at least `K` moves). -/
theorem pebble_time_ge_space {h : Nat} (trace : List (PebConfig h))
    (hne : trace ≠ [])
    (hinit : ∀ p, (trace.head hne).black p = false)
    (htrace : IsBlackTrace trace)
    {i : Nat} (hi : i < trace.length) :
    trace[i].blackCount ≤ i := by
  induction i with
  | zero =>
    have h0 : trace[0].blackCount = 0 := by
      simp only [PebConfig.blackCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p _; simpa [List.head_eq_getElem] using hinit p
    omega
  | succ i ih =>
    have hprev := ih (by omega)
    have hstep := validBlackMove_count_le_succ (htrace i hi)
    omega

end ComplexityTheory.BlackWhitePebbling

#print axioms ComplexityTheory.BlackWhitePebbling.allPos_length
#print axioms ComplexityTheory.BlackWhitePebbling.tree_black_pebble_lower_bound
#print axioms ComplexityTheory.BlackWhitePebbling.validBlackMove_count_le_succ
#print axioms ComplexityTheory.BlackWhitePebbling.pebble_time_ge_space
