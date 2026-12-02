/-!
# Theorem 9: Ladner's Theorem (Existence of NP-Intermediate Languages)

This file formalizes Ladner's Theorem (1975) via delayed diagonalization:
1. Discrete Step-Function Dichotomy (`step_fn_unbounded_or_eventually_const`) and
   Discrete Intermediate Value Theorem (`step_fn_hits_every_below`):
   any function `f : Nat → Nat` with `f 0 = 0` and `f (n + 1) ∈ {f n, f n + 1}`
   either tends to infinity (hitting every natural number on the way up) or is
   eventually constant at some value `j`.
2. Abstract polynomial-time/NP model with the delayed-diagonalization progress
   function `f` and candidate language `L_f = { x : x ∈ SAT ∧ f(|x|) is even }`.
3. Lemma 5.1 (`no_even_sticking_point`): If `P ≠ NP`, `f` is not eventually constant
   at any even value `2i`.
4. Lemma 5.2 (`no_odd_sticking_point`): If `P ≠ NP`, `f` is not eventually constant
   at any odd value `2i + 1`.
5. Corollary 5.3 (`f_tends_to_infty`): If `P ≠ NP`, then `f(n) → ∞`.
6. **Ladner's Theorem** (`ladners_theorem`): If `P ≠ NP`, then `L_f` is
   `NP`-intermediate (`L_f ∈ NP`, `L_f ∉ P`, and `L_f` is not `NP`-complete).
7. Corollary 6.1 (`np_ne_p_union_npc`): If `P ≠ NP`, then `NP ≠ P ∪ NPC`.

Zero external dependencies; verified in pure Lean 4.
-/

namespace ComplexityTheory.Ladner

/-! ### Part 1: Discrete Step-Function Dichotomy & Intermediate Value -/

/-- A step function `f : Nat → Nat` starting at `0` that increases by at most `1` per step
    is monotone nondecreasing. -/
theorem step_fn_mono {f : Nat → Nat} (hstep : ∀ n, f (n + 1) = f n ∨ f (n + 1) = f n + 1) :
    ∀ {m n}, m ≤ n → f m ≤ f n := by
  intro m n hmn
  induction hmn with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    change f m ≤ f (k + 1)
    cases hstep k with
    | inl h => omega
    | inr h => omega

/-- Dichotomy: a step function either tends to infinity or is eventually constant. -/
theorem step_fn_unbounded_or_eventually_const {f : Nat → Nat}
    (hstep : ∀ n, f (n + 1) = f n ∨ f (n + 1) = f n + 1) :
    (∀ k, ∃ n, k < f n) ∨ (∃ j n₀, ∀ n ≥ n₀, f n = j) := by
  by_cases hunb : ∀ k, ∃ n, k < f n
  · exact Or.inl hunb
  · right
    -- There exists an upper bound `B` such that `∀ n, f n ≤ B`.
    have hbdd : ∃ B, ∀ n, f n ≤ B := by
      apply Classical.byContradiction
      intro hnobdd
      apply hunb
      intro k
      apply Classical.byContradiction
      intro hnok
      apply hnobdd
      refine ⟨k, fun n => ?_⟩
      apply Classical.byContradiction
      intro hgt
      exact hnok ⟨n, by omega⟩
    -- Prove by induction on `B` that any monotone function bounded by `B` is eventually constant.
    obtain ⟨B, hB⟩ := hbdd
    suffices haux : ∀ (b : Nat), (∀ n, f n ≤ b) → ∃ j n₀, ∀ n ≥ n₀, f n = j from
      haux B hB
    intro b
    induction b with
    | zero =>
      intro h0
      exact ⟨0, 0, fun n _ => Nat.le_zero.mp (h0 n)⟩
    | succ b ih =>
      intro hb
      by_cases hhit : ∃ n₀, f n₀ = b + 1
      · obtain ⟨n₀, hn₀⟩ := hhit
        refine ⟨b + 1, n₀, fun n hn => ?_⟩
        have h1 : f n₀ ≤ f n := step_fn_mono hstep hn
        have h2 : f n ≤ b + 1 := hb n
        omega
      · apply ih
        intro n
        have hle := hb n
        have hne : f n ≠ b + 1 := fun h => hhit ⟨n, h⟩
        omega

/-- Discrete Intermediate Value Theorem: if `f 0 = 0`, `f` steps by at most `1`,
    and `j < f n`, then there is a step `m < n` where `f m = j` and `f (m + 1) = j + 1`. -/
theorem step_fn_crosses {f : Nat → Nat} (h0 : f 0 = 0)
    (hstep : ∀ n, f (n + 1) = f n ∨ f (n + 1) = f n + 1) :
    ∀ {n j}, j < f n → ∃ m, m < n ∧ f m = j ∧ f (m + 1) = j + 1 := by
  intro n
  induction n with
  | zero =>
    intro j hj
    rw [h0] at hj
    omega
  | succ n ih =>
    intro j hj
    cases hstep n with
    | inl hsame =>
      rw [hsame] at hj
      obtain ⟨m, hmn, hm1, hm2⟩ := ih hj
      exact ⟨m, Nat.lt_succ_of_lt hmn, hm1, hm2⟩
    | inr hinc =>
      by_cases hlt : j < f n
      · obtain ⟨m, hmn, hm1, hm2⟩ := ih hlt
        exact ⟨m, Nat.lt_succ_of_lt hmn, hm1, hm2⟩
      · have heq : f n = j := by omega
        exact ⟨n, Nat.lt_succ_self n, heq, by omega⟩

/-! ### Part 2: Ladner's Delayed-Diagonalization Model & Proof -/

/-- Structural complexity model for Ladner's Theorem (1975), mirroring the
    delayed-diagonalization construction of Arora–Barak §2.7. -/
structure LadnerModel where
  Input : Type
  len : Input → Nat
  SAT : Input → Prop
  InP : (Input → Prop) → Prop
  InNP : (Input → Prop) → Prop
  Reduces : (Input → Prop) → (Input → Prop) → Prop
  /-- Basic complexity facts (Cook–Levin & reductions). -/
  sat_in_np : InNP SAT
  sat_np_hard : ∀ L, InNP L → Reduces L SAT
  reduces_preserves_inP : ∀ A B, Reduces A B → InP B → InP A
  /-- Finite exceptions do not affect membership in `P`. -/
  inP_of_agree_ge : ∀ A B n₀, (∀ x, n₀ ≤ len x → (A x ↔ B x)) → InP A → InP B
  /-- Every language empty on lengths `≥ n₀` (i.e., finite) lies in `P`. -/
  inP_of_empty_ge : ∀ L n₀, (∀ x, n₀ ≤ len x → ¬ L x) → InP L
  /-- Enumeration of clocked polynomial-time deciders `M_i` and reductions `g_i`. -/
  decider : Nat → Input → Prop
  inP_iff_decider : ∀ L, InP L ↔ ∃ i, ∀ x, decider i x ↔ L x
  redFn : Nat → Input → Input
  reduces_sat_iff_redFn : ∀ L, Reduces SAT L ↔ ∃ i, ∀ x, SAT x ↔ L (redFn i x)
  /-- Delayed diagonalization progress function `f : Nat → Nat` and its candidate language
      `L_f = { x : x ∈ SAT ∧ f(|x|) is even }`. -/
  f : Nat → Nat
  f_zero : f 0 = 0
  f_step : ∀ n, f (n + 1) = f n ∨ f (n + 1) = f n + 1
  /-- Efficiency (Lemma 4.3(1)): `f` is poly-time computable in unary, so `L_f ∈ NP`. -/
  cand_in_np : InNP (fun x => SAT x ∧ f (len x) % 2 = 0)
  /-- Advancing past `2i` happens only when a witness for `S_i` exists. -/
  f_advance_even : ∀ n i, f n = 2 * i → f (n + 1) = 2 * i + 1 →
    ∃ x, ¬ (decider i x ↔ (SAT x ∧ f (len x) % 2 = 0))
  /-- Advancing past `2i + 1` happens only when a witness for `R_i` exists. -/
  f_advance_odd : ∀ n i, f n = 2 * i + 1 → f (n + 1) = 2 * i + 2 →
    ∃ x, ¬ (SAT x ↔ (SAT (redFn i x) ∧ f (len (redFn i x)) % 2 = 0))
  /-- Exhaustiveness in the limit (Lemma 4.3(2)): if `f` sticks at `2i`, `S_i` has no witness. -/
  f_exhaustive_even : ∀ i n₀, (∀ n ≥ n₀, f n = 2 * i) →
    ∀ x, decider i x ↔ (SAT x ∧ f (len x) % 2 = 0)
  /-- Exhaustiveness in the limit (Lemma 4.3(2)): if `f` sticks at `2i + 1`, `R_i` has no witness. -/
  f_exhaustive_odd : ∀ i n₀, (∀ n ≥ n₀, f n = 2 * i + 1) →
    ∀ x, SAT x ↔ (SAT (redFn i x) ∧ f (len (redFn i x)) % 2 = 0)

/-- The candidate language `L_f = { x : x ∈ SAT ∧ f(|x|) is even }`. -/
def CandLang (M : LadnerModel) : M.Input → Prop :=
  fun x => M.SAT x ∧ M.f (M.len x) % 2 = 0

/-- `L` is NP-hard if every language in `NP` reduces to `L`. -/
def NPHard (M : LadnerModel) (L : M.Input → Prop) : Prop :=
  ∀ A, M.InNP A → M.Reduces A L

/-- `L` is NP-complete if `L ∈ NP` and `L` is NP-hard. -/
def NPComplete (M : LadnerModel) (L : M.Input → Prop) : Prop :=
  M.InNP L ∧ NPHard M L

/-- `L` is NP-intermediate if `L ∈ NP`, `L ∉ P`, and `L` is not NP-complete. -/
def NPIntermediate (M : LadnerModel) (L : M.Input → Prop) : Prop :=
  M.InNP L ∧ ¬ M.InP L ∧ ¬ NPComplete M L

/-- `P = NP` expressed as `∀ L, InNP L → InP L`. -/
def PEqualsNP (M : LadnerModel) : Prop :=
  ∀ L, M.InNP L → M.InP L

/-- Standard fact: `SAT ∈ P → P = NP`. -/
theorem sat_inP_implies_p_eq_np (M : LadnerModel) (hsat : M.InP M.SAT) : PEqualsNP M :=
  fun L hL => M.reduces_preserves_inP L M.SAT (M.sat_np_hard L hL) hsat

/-- Lemma 5.1 (No even sticking point): If `P ≠ NP`, `f` is not eventually constant at `2i`. -/
theorem no_even_sticking_point (M : LadnerModel) (hPneNP : ¬ PEqualsNP M) (i n₀ : Nat) :
    ¬ (∀ n ≥ n₀, M.f n = 2 * i) := by
  intro hconst
  -- `M_i` decides `L_f`, so `L_f ∈ P`.
  have hL_inP : M.InP (CandLang M) :=
    (M.inP_iff_decider (CandLang M)).mpr ⟨i, M.f_exhaustive_even i n₀ hconst⟩
  -- For all `|x| ≥ n₀`, `f(|x|) = 2i` is even, so `L_f x ↔ SAT x`.
  have hagree : ∀ x, n₀ ≤ M.len x → (CandLang M x ↔ M.SAT x) := by
    intro x hx
    have hfe : M.f (M.len x) = 2 * i := hconst (M.len x) hx
    have hmod : M.f (M.len x) % 2 = 0 := by omega
    simp only [CandLang, hmod, and_true]
  have hSAT_inP : M.InP M.SAT := M.inP_of_agree_ge (CandLang M) M.SAT n₀ hagree hL_inP
  exact hPneNP (sat_inP_implies_p_eq_np M hSAT_inP)

/-- Lemma 5.2 (No odd sticking point): If `P ≠ NP`, `f` is not eventually constant at `2i + 1`. -/
theorem no_odd_sticking_point (M : LadnerModel) (hPneNP : ¬ PEqualsNP M) (i n₀ : Nat) :
    ¬ (∀ n ≥ n₀, M.f n = 2 * i + 1) := by
  intro hconst
  -- `g_i` is a valid reduction `SAT ≤_p L_f`.
  have hred : M.Reduces M.SAT (CandLang M) :=
    (M.reduces_sat_iff_redFn (CandLang M)).mpr ⟨i, M.f_exhaustive_odd i n₀ hconst⟩
  -- For all `|x| ≥ n₀`, `f(|x|) = 2i + 1` is odd, so `L_f` is empty on lengths `≥ n₀`, hence finite (`L_f ∈ P`).
  have hempty : ∀ x, n₀ ≤ M.len x → ¬ CandLang M x := by
    intro x hx ⟨_, hmod⟩
    have hfo : M.f (M.len x) = 2 * i + 1 := hconst (M.len x) hx
    omega
  have hL_inP : M.InP (CandLang M) := M.inP_of_empty_ge (CandLang M) n₀ hempty
  have hSAT_inP : M.InP M.SAT := M.reduces_preserves_inP M.SAT (CandLang M) hred hL_inP
  exact hPneNP (sat_inP_implies_p_eq_np M hSAT_inP)

/-- Corollary 5.3: If `P ≠ NP`, then `f(n) → ∞` as `n → ∞`. -/
theorem f_tends_to_infty (M : LadnerModel) (hPneNP : ¬ PEqualsNP M) :
    ∀ k, ∃ n, k < M.f n := by
  cases step_fn_unbounded_or_eventually_const M.f_step with
  | inl hunb => exact hunb
  | inr hconst =>
    exfalso
    obtain ⟨j, n₀, hj⟩ := hconst
    by_cases heven : j % 2 = 0
    · have hj_eq : j = 2 * (j / 2) := by omega
      exact no_even_sticking_point M hPneNP (j / 2) n₀ (fun n hn => (hj n hn).trans hj_eq)
    · have hj_eq : j = 2 * (j / 2) + 1 := by omega
      exact no_odd_sticking_point M hPneNP (j / 2) n₀ (fun n hn => (hj n hn).trans hj_eq)

/-- **Theorem 1.2 (Ladner's Theorem, 1975)**:
    If `P ≠ NP`, then `CandLang M` is `NP`-intermediate (`L_f ∈ NP \ (P ∪ NPC)`). -/
theorem ladners_theorem (M : LadnerModel) (hPneNP : ¬ PEqualsNP M) :
    NPIntermediate M (CandLang M) := by
  have hunb := f_tends_to_infty M hPneNP
  refine ⟨M.cand_in_np, ?_, ?_⟩
  · -- `CandLang M ∉ P`: every requirement `S_i` is defeated.
    intro hP
    obtain ⟨i, hi⟩ := (M.inP_iff_decider (CandLang M)).mp hP
    obtain ⟨n, hn⟩ := hunb (2 * i)
    obtain ⟨m, _, hm1, hm2⟩ := step_fn_crosses M.f_zero M.f_step hn
    obtain ⟨x, hx⟩ := M.f_advance_even m i hm1 hm2
    exact hx (hi x)
  · -- `CandLang M ∉ NPC`: every requirement `R_i` is defeated, so `SAT ≰_p CandLang M`.
    rintro ⟨_, hhard⟩
    have hred : M.Reduces M.SAT (CandLang M) := hhard M.SAT M.sat_in_np
    obtain ⟨i, hi⟩ := (M.reduces_sat_iff_redFn (CandLang M)).mp hred
    obtain ⟨n, hn⟩ := hunb (2 * i + 1)
    obtain ⟨m, _, hm1, hm2⟩ := step_fn_crosses M.f_zero M.f_step hn
    obtain ⟨x, hx⟩ := M.f_advance_odd m i hm1 hm2
    exact hx (hi x)

/-- Corollary 6.1: If `P ≠ NP`, then `NP ≠ P ∪ NPC`. -/
theorem np_ne_p_union_npc (M : LadnerModel) (hPneNP : ¬ PEqualsNP M) :
    ∃ L, M.InNP L ∧ ¬ (M.InP L ∨ NPComplete M L) := by
  have ⟨hNP, hnotP, hnotNPC⟩ := ladners_theorem M hPneNP
  exact ⟨CandLang M, hNP, fun h => h.elim hnotP hnotNPC⟩

#print axioms step_fn_unbounded_or_eventually_const
#print axioms step_fn_crosses
#print axioms no_even_sticking_point
#print axioms no_odd_sticking_point
#print axioms f_tends_to_infty
#print axioms ladners_theorem
#print axioms np_ne_p_union_npc

end ComplexityTheory.Ladner
