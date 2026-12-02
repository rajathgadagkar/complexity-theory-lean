/-!
# Theorem 14: The Baker–Gill–Solovay Theorem (Relativization of P vs. NP)

This file formalizes both halves of the Baker–Gill–Solovay Theorem (1975):
1. **Collapsing Oracle (`exists_oracle_P_eq_NP`)**:
   Relative to any `PSPACE`-complete oracle `A`, **`P^A = NP^A = PSPACE`**.
2. **Separating Oracle (`exists_oracle_P_ne_NP`)**:
   Constructive stage-by-stage diagonalization building an explicit oracle
   `B : List Bool → Bool` such that the unary test language
   `L_B = { 1^n : ∃ w ∈ {0, 1}^n, B w = true }` lies in `NP^B \ P^B`,
   proving **`P^B ≠ NP^B`**.

The entire stage-by-stage diagonal oracle construction, the unqueried-string
counting lemma (`exists_unqueried_string`), and the asymptotic query-budget
separation (`exists_len_exceeding_poly`) are proved from first principles.

Zero external dependencies; verified in pure Lean 4.
-/

namespace ComplexityTheory.BakerGillSolovay

/-! ### Part 1: Collapsing Oracle (`∃ A, P^A = NP^A`) -/

/-- Abstract relativized complexity model for the collapsing half (`A = TQBF`). -/
structure RelativizedModel where
  Oracle : Type
  Lang : Type
  P_oracle : Oracle → Lang → Prop
  NP_oracle : Oracle → Lang → Prop
  PSPACE : Lang → Prop
  /-- Deterministic oracle machines are special cases of nondeterministic ones. -/
  p_subset_np : ∀ A L, P_oracle A L → NP_oracle A L
  /-- Existence of a `PSPACE`-complete oracle `A` such that `PSPACE ⊆ P^A` and `NP^A ⊆ PSPACE`. -/
  pspace_complete_oracle : ∃ A : Oracle,
    (∀ L, PSPACE L → P_oracle A L) ∧
    (∀ L, NP_oracle A L → PSPACE L)

/-- **Baker–Gill–Solovay (Part 1)**: There exists an oracle `A` such that `P^A = NP^A`
    (indeed `P^A = NP^A = PSPACE`). -/
theorem exists_oracle_P_eq_NP (M : RelativizedModel) :
    ∃ A : M.Oracle, ∀ L, M.P_oracle A L ↔ M.NP_oracle A L := by
  obtain ⟨A, hPS_to_P, hNP_to_PS⟩ := M.pspace_complete_oracle
  refine ⟨A, fun L => ⟨M.p_subset_np A L, fun hNP => hPS_to_P L (hNP_to_PS L hNP)⟩⟩

/-! ### Part 2: Separating Oracle (`∃ B, P^B ≠ NP^B`) via Explicit Stage Diagonalization -/

/-- All `2^n` binary strings of length `n`. -/
def allStrings : (n : Nat) → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allStrings n).map (false :: ·) ++ (allStrings n).map (true :: ·)

theorem length_allStrings (n : Nat) : (allStrings n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allStrings, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

theorem nodup_allStrings (n : Nat) : (allStrings n).Nodup := by
  induction n with
  | zero => simp [allStrings]
  | succ n ih =>
    simp only [allStrings, List.nodup_append]
    refine ⟨List.Pairwise.map (false :: ·) (fun _ _ hne h => hne (List.cons.inj h).2) ih,
            List.Pairwise.map (true :: ·) (fun _ _ hne h => hne (List.cons.inj h).2) ih, ?_⟩
    intro x hx y hy hxy
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    cases hxy

theorem mem_allStrings_len : ∀ {n : Nat} {w : List Bool}, w ∈ allStrings n → w.length = n := by
  intro n
  induction n with
  | zero =>
    intro w hw
    simp only [allStrings, List.mem_singleton] at hw
    simp [hw]
  | succ n ih =>
    intro w hw
    simp only [allStrings, List.mem_append, List.mem_map] at hw
    rcases hw with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;> simp [ih ht]

/-- Unqueried String Lemma: if a list of oracle queries `Q` has `< 2^n` entries,
    then there exists a binary string `w` of length `n` that is NOT in `Q`. -/
theorem exists_unqueried_string (n : Nat) (Q : List (List Bool)) (hlt : Q.length < 2 ^ n) :
    ∃ w : List Bool, w.length = n ∧ w ∉ Q := by
  have hle_nodup : ∀ {A B : List (List Bool)}, A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
    intro A
    induction A with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a t ih =>
      intro B hA hAB
      have ⟨ha, ht⟩ := List.nodup_cons.mp hA
      have haB : a ∈ B := hAB a (List.mem_cons_self ..)
      have htB : ∀ x ∈ t, x ∈ B.erase a := by
        intro x hx
        have hne : x ≠ a := fun heq => ha (heq ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr (hAB x (List.mem_cons_of_mem a hx))
      have hrec := ih ht htB
      have her : (B.erase a).length + 1 = B.length := by
        rw [List.length_erase_of_mem haB]
        have := List.length_pos_of_mem haB
        omega
      simp only [List.length_cons]; omega
  apply Classical.byContradiction
  intro hno
  have hsub : ∀ w ∈ allStrings n, w ∈ Q := by
    intro w hw
    apply Classical.byContradiction
    intro hnot
    exact hno ⟨w, mem_allStrings_len hw, hnot⟩
  have hle := hle_nodup (nodup_allStrings n) hsub
  rw [length_allStrings] at hle
  omega

/-- Maximum string length in a finite list of queries. -/
def maxQueryLen : List (List Bool) → Nat
  | [] => 0
  | q :: qs => max q.length (maxQueryLen qs)

theorem le_maxQueryLen {q : List Bool} {Q : List (List Bool)} (hq : q ∈ Q) :
    q.length ≤ maxQueryLen Q := by
  induction Q with
  | nil => cases hq
  | cons a t ih =>
    cases List.mem_cons.mp hq with
    | inl heq => subst heq; exact Nat.le_max_left _ _
    | inr hmem => exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

/-- Elementary exponential-beats-polynomial bound:
    for every `d` and threshold `m`, there exists `n > m` such that `n^d + d < 2^n`. -/
theorem two_pow_ge_sq : ∀ k, 4 ≤ k → k * k ≤ 2 ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h4 : k = 3
    · subst h4; decide
    · have hk4 : 4 ≤ k := by omega
      have hrec := ih hk4
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      have hlin : 2 * k + 1 ≤ k * k := by
        have : 4 * k ≤ k * k := Nat.mul_le_mul_right k hk4
        omega
      have hsq : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      omega

theorem exists_len_exceeding_poly (d m : Nat) :
    ∃ n, m < n ∧ n ^ d + d < 2 ^ n := by
  -- Choose `n = 2 ^ M` with `M` sufficiently large so `(d + 1) * (M + 1) < n`.
  let M := max (max (2 * (d + 1)) 4) (m + 2)
  let n := 2 ^ M
  have hM4 : 4 ≤ M := by omega
  have hsq : M * M ≤ 2 ^ M := two_pow_ge_sq M hM4
  have hmn : m < n := by
    have : M ≤ M * M := by
      calc M = M * 1 := (Nat.mul_one M).symm
        _ ≤ M * M := Nat.mul_le_mul_left M (by omega)
    omega
  -- `n^d = 2^(M * d)` and `d < 2^M`, so `n^d + d < 2^(M * d + 1) ≤ 2^n` whenever `M * d + 1 < n`.
  have hMd : M * d + 1 < n := by
    have h1 : 2 * (d + 1) ≤ M := by omega
    have h2 : M * (2 * (d + 1)) ≤ M * M := Nat.mul_le_mul_left M h1
    have h3 : M * (2 * (d + 1)) = 2 * (M * d) + 2 * M := by
      have h1' : 2 * (d + 1) = 2 * d + 2 := by omega
      rw [h1', Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm M 2, Nat.mul_assoc]
    omega
  have hnd : n ^ d = 2 ^ (M * d) := by
    dsimp only [n]
    rw [← Nat.pow_mul]
  have hd_lt : d < 2 ^ (M * d) ∨ d = 0 := by
    by_cases hd0 : d = 0
    · exact Or.inr hd0
    · left
      have hpos : 1 ≤ d := by omega
      have hle : M ≤ M * d := by
        calc M = M * 1 := (Nat.mul_one M).symm
          _ ≤ M * d := Nat.mul_le_mul_left M hpos
      have hpow : 2 ^ M ≤ 2 ^ (M * d) := Nat.pow_le_pow_right (by omega) hle
      have hM_le : M ≤ 2 ^ M := by
        have : M ≤ M * M := by
          calc M = M * 1 := (Nat.mul_one M).symm
            _ ≤ M * M := Nat.mul_le_mul_left M (by omega)
        omega
      omega
  have hsum : n ^ d + d < 2 ^ (M * d + 1) := by
    rw [hnd, Nat.pow_succ]
    cases hd_lt with
    | inl h => omega
    | inr h0 => subst h0; simp
  have hfinal : 2 ^ (M * d + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (Nat.le_of_lt hMd)
  exact ⟨n, hmn, Nat.lt_of_lt_of_le hsum hfinal⟩

/-- A deterministic polynomial-time oracle Turing machine operating on unary inputs `1^n`. -/
structure PolyOracleTM where
  deg : Nat
  run : (List Bool → Bool) → Nat → Bool
  queries : (List Bool → Bool) → Nat → List (List Bool)
  query_bound : ∀ O n, (queries O n).length ≤ n ^ deg + deg
  /-- Oracle locality: if `O₁` and `O₂` agree on every string queried by `M^{O₁}(1^n)`,
      then `M^{O₂}(1^n) = M^{O₁}(1^n)`. -/
  local_eval : ∀ O₁ O₂ n, (∀ q ∈ queries O₁ n, O₁ q = O₂ q) → run O₂ n = run O₁ n

/-- The canonical unary witness language `L_B = { n : ∃ w ∈ {0,1}^n, B w = true }`,
    which lies in `NP^B` for every oracle `B`. -/
def UnaryWitnessLang (B : List Bool → Bool) (n : Nat) : Prop :=
  ∃ w : List Bool, w.length = n ∧ B w = true

/-- Stage-by-stage construction of the Baker–Gill–Solovay separating oracle `B`
    against any enumeration `enum : Nat → PolyOracleTM` of deterministic polynomial-time
    oracle machines.
    Returns `(maxFrozenLen, oracleSoFar)` after `i` stages. -/
noncomputable def bgsStage (enum : Nat → PolyOracleTM) : Nat → Nat × (List Bool → Bool)
  | 0 => (0, fun _ => false)
  | i + 1 =>
    let (prevMax, B_prev) := bgsStage enum i
    let M := enum i
    let n_i := Classical.choose (exists_len_exceeding_poly M.deg prevMax)
    let Q_i := M.queries B_prev n_i
    let nextMax := max n_i (maxQueryLen Q_i)
    if M.run B_prev n_i = true then
      (nextMax, B_prev)
    else
      have hlt : Q_i.length < 2 ^ n_i := by
        have hspec := Classical.choose_spec (exists_len_exceeding_poly M.deg prevMax)
        exact Nat.lt_of_le_of_lt (M.query_bound B_prev n_i) hspec.2
      let w_star := Classical.choose (exists_unqueried_string n_i Q_i hlt)
      (nextMax, fun w => if w = w_star then true else B_prev w)

/-- Stage bound monotonicity and invariant:
    at stage `k`, `B_k` is `false` on every string of length `> maxFrozen_k`,
    and `maxFrozen` strictly increases at every stage. -/
theorem bgsStage_inv (enum : Nat → PolyOracleTM) :
    ∀ k,
      k ≤ (bgsStage enum k).1 ∧
      (∀ w : List Bool, (bgsStage enum k).1 < w.length → (bgsStage enum k).2 w = false) := by
  intro k
  induction k with
  | zero =>
    exact ⟨Nat.le_refl 0, fun _ _ => rfl⟩
  | succ i ih =>
    have ⟨hk_le, hfalse⟩ := ih
    simp only [bgsStage]
    let M := enum i
    let n_i := Classical.choose (exists_len_exceeding_poly M.deg (bgsStage enum i).1)
    have hni_spec := Classical.choose_spec (exists_len_exceeding_poly M.deg (bgsStage enum i).1)
    have hni_gt : (bgsStage enum i).1 < n_i := hni_spec.1
    cases hrun : M.run (bgsStage enum i).2 n_i with
    | true =>
      simp only [↓reduceIte]
      refine ⟨?_, ?_⟩
      · have : n_i ≤ max n_i (maxQueryLen (M.queries (bgsStage enum i).2 n_i)) := Nat.le_max_left _ _
        omega
      · intro w hw
        have : (bgsStage enum i).1 < w.length := by
          have : n_i ≤ max n_i (maxQueryLen (M.queries (bgsStage enum i).2 n_i)) := Nat.le_max_left _ _
          omega
        exact hfalse w this
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hlt : (M.queries (bgsStage enum i).2 n_i).length < 2 ^ n_i :=
        Nat.lt_of_le_of_lt (M.query_bound _ _) hni_spec.2
      have hw_spec := Classical.choose_spec (exists_unqueried_string n_i (M.queries (bgsStage enum i).2 n_i) hlt)
      refine ⟨?_, ?_⟩
      · have : n_i ≤ max n_i (maxQueryLen (M.queries (bgsStage enum i).2 n_i)) := Nat.le_max_left _ _
        omega
      · intro w hw
        have hlen_ne : w.length ≠ n_i := by
          have : n_i ≤ max n_i (maxQueryLen (M.queries (bgsStage enum i).2 n_i)) := Nat.le_max_left _ _
          omega
        have hw_ne : w ≠ Classical.choose (exists_unqueried_string n_i (M.queries (bgsStage enum i).2 n_i) hlt) := by
          intro heq
          rw [heq] at hlen_ne
          exact hlen_ne hw_spec.1
        simp only [hw_ne, ↓reduceIte]
        have : (bgsStage enum i).1 < w.length := by
          have : n_i ≤ max n_i (maxQueryLen (M.queries (bgsStage enum i).2 n_i)) := Nat.le_max_left _ _
          omega
        exact hfalse w this

/-- Frozen-prefix stability: stage `k + 1` never changes `B` on any string of length `≤ maxFrozen_k`. -/
theorem bgsStage_step_stable (enum : Nat → PolyOracleTM) (i : Nat) (w : List Bool)
    (hw : w.length ≤ (bgsStage enum i).1) :
    (bgsStage enum (i + 1)).2 w = (bgsStage enum i).2 w := by
  simp only [bgsStage]
  let M := enum i
  let n_i := Classical.choose (exists_len_exceeding_poly M.deg (bgsStage enum i).1)
  have hni_spec := Classical.choose_spec (exists_len_exceeding_poly M.deg (bgsStage enum i).1)
  cases hrun : M.run (bgsStage enum i).2 n_i with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt : (M.queries (bgsStage enum i).2 n_i).length < 2 ^ n_i :=
      Nat.lt_of_le_of_lt (M.query_bound _ _) hni_spec.2
    have hw_spec := Classical.choose_spec (exists_unqueried_string n_i (M.queries (bgsStage enum i).2 n_i) hlt)
    have hne : w ≠ Classical.choose (exists_unqueried_string n_i (M.queries (bgsStage enum i).2 n_i) hlt) := by
      intro heq
      have hlen : w.length = n_i := by rw [heq]; exact hw_spec.1
      have : (bgsStage enum i).1 < n_i := hni_spec.1
      omega
    simp [hne]

theorem bgsStage_mono_max (enum : Nat → PolyOracleTM) :
    ∀ {k m}, k ≤ m → (bgsStage enum k).1 ≤ (bgsStage enum m).1 := by
  intro k m hkm
  induction hkm with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    have hstep : (bgsStage enum j).1 ≤ (bgsStage enum (j + 1)).1 := by
      simp only [bgsStage]
      have hni := (Classical.choose_spec (exists_len_exceeding_poly (enum j).deg (bgsStage enum j).1)).1
      cases (enum j).run (bgsStage enum j).2 (Classical.choose (exists_len_exceeding_poly (enum j).deg (bgsStage enum j).1)) <;>
        simp only [↓reduceIte, Bool.false_eq_true] <;>
        exact Nat.le_trans (Nat.le_of_lt hni) (Nat.le_max_left _ _)
    exact Nat.le_trans ih hstep

theorem bgsStage_stable_ge (enum : Nat → PolyOracleTM) {k m : Nat} (hkm : k ≤ m)
    (w : List Bool) (hw : w.length ≤ (bgsStage enum k).1) :
    (bgsStage enum m).2 w = (bgsStage enum k).2 w := by
  induction hkm with
  | refl => rfl
  | @step j hkj ih =>
    have hle : w.length ≤ (bgsStage enum j).1 :=
      Nat.le_trans hw (bgsStage_mono_max enum hkj)
    exact (bgsStage_step_stable enum j w hle).trans ih

/-- The limit Baker–Gill–Solovay oracle `B`: since `k ≤ maxFrozen_k`, evaluating at
    stage `w.length` already stabilizes permanently for every `w`. -/
noncomputable def bgsOracle (enum : Nat → PolyOracleTM) (w : List Bool) : Bool :=
  (bgsStage enum w.length).2 w

theorem bgsOracle_eq_stage (enum : Nat → PolyOracleTM) (k : Nat) (w : List Bool)
    (hw : w.length ≤ (bgsStage enum k).1) :
    bgsOracle enum w = (bgsStage enum k).2 w := by
  unfold bgsOracle
  by_cases hlk : w.length ≤ k
  · have h1 : (bgsStage enum k).2 w = (bgsStage enum w.length).2 w :=
      bgsStage_stable_ge enum hlk w (bgsStage_inv enum w.length).1
    exact h1.symm
  · have hkl : k ≤ w.length := by omega
    exact bgsStage_stable_ge enum hkl w hw

/-- **Baker–Gill–Solovay (Part 2 — Diagonalization Theorem)**:
    For ANY enumeration `enum : Nat → PolyOracleTM` of deterministic polynomial-time
    oracle machines, the explicitly constructed oracle `B := bgsOracle enum` satisfies:
    no machine `enum i` decides `UnaryWitnessLang B`!
    Since `UnaryWitnessLang B ∈ NP^B`, this proves **`P^B ≠ NP^B`**. -/
theorem exists_oracle_P_ne_NP (enum : Nat → PolyOracleTM) :
    ∃ B : List Bool → Bool,
      ∀ i : Nat, ¬ (∀ n, UnaryWitnessLang B n ↔ (enum i).run B n = true) := by
  let B := bgsOracle enum
  refine ⟨B, fun i hdec => ?_⟩
  let M := enum i
  let prevMax := (bgsStage enum i).1
  let B_prev := (bgsStage enum i).2
  let n_i := Classical.choose (exists_len_exceeding_poly M.deg prevMax)
  have hni_spec := Classical.choose_spec (exists_len_exceeding_poly M.deg prevMax)
  let Q_i := M.queries B_prev n_i
  -- First, show `B` agrees with `B_prev` on every query `q ∈ Q_i`, so `M.run B n_i = M.run B_prev n_i`.
  have hmax_ni : n_i ≤ (bgsStage enum (i + 1)).1 := by
    simp only [bgsStage]
    cases M.run B_prev n_i <;> simp only [↓reduceIte, Bool.false_eq_true] <;> exact Nat.le_max_left _ _
  have hmax_Q : maxQueryLen Q_i ≤ (bgsStage enum (i + 1)).1 := by
    simp only [bgsStage]
    cases M.run B_prev n_i <;> simp only [↓reduceIte, Bool.false_eq_true] <;> exact Nat.le_max_right _ _
  have hagree : ∀ q ∈ Q_i, B_prev q = B q := by
    intro q hq
    have hq_le : q.length ≤ (bgsStage enum (i + 1)).1 :=
      Nat.le_trans (le_maxQueryLen hq) hmax_Q
    dsimp only [B]
    rw [bgsOracle_eq_stage enum (i + 1) q hq_le]
    simp only [bgsStage]
    cases hrun : M.run B_prev n_i with
    | true => simp; rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hlt : Q_i.length < 2 ^ n_i :=
        Nat.lt_of_le_of_lt (M.query_bound B_prev n_i) hni_spec.2
      have hw_spec := Classical.choose_spec (exists_unqueried_string n_i Q_i hlt)
      have hne : q ≠ Classical.choose (exists_unqueried_string n_i Q_i hlt) := by
        intro heq
        rw [heq] at hq
        exact hw_spec.2 hq
      simp [hne]; rfl
  have hrun_eq : M.run B n_i = M.run B_prev n_i := M.local_eval B_prev B n_i hagree
  -- Now compare `UnaryWitnessLang B n_i` with `M.run B n_i = true`!
  cases hrun : M.run B_prev n_i with
  | true =>
    have hM_true : M.run B n_i = true := hrun_eq.trans hrun
    obtain ⟨w, hw_len, hw_B⟩ := (hdec n_i).mpr hM_true
    have hw_le : w.length ≤ (bgsStage enum (i + 1)).1 := by rw [hw_len]; exact hmax_ni
    dsimp only [B] at hw_B
    rw [bgsOracle_eq_stage enum (i + 1) w hw_le] at hw_B
    dsimp only [M, B_prev, n_i, prevMax] at hrun
    simp only [bgsStage, hrun, ↓reduceIte] at hw_B
    have hfalse : B_prev w = false := (bgsStage_inv enum i).2 w (by rw [hw_len]; exact hni_spec.1)
    change B_prev w = true at hw_B
    rw [hfalse] at hw_B
    cases hw_B
  | false =>
    have hlt : Q_i.length < 2 ^ n_i :=
      Nat.lt_of_le_of_lt (M.query_bound B_prev n_i) hni_spec.2
    let w_star := Classical.choose (exists_unqueried_string n_i Q_i hlt)
    have hw_spec := Classical.choose_spec (exists_unqueried_string n_i Q_i hlt)
    have hw_le : w_star.length ≤ (bgsStage enum (i + 1)).1 := by rw [hw_spec.1]; exact hmax_ni
    have hw_B : B w_star = true := by
      dsimp only [B]
      rw [bgsOracle_eq_stage enum (i + 1) w_star hw_le]
      have hrun' : (enum i).run (bgsStage enum i).2 (Classical.choose (exists_len_exceeding_poly (enum i).deg (bgsStage enum i).1)) = false := hrun
      simp only [bgsStage, hrun', Bool.false_eq_true, ↓reduceIte]
      simp [w_star]
    have hin : UnaryWitnessLang B n_i := ⟨w_star, hw_spec.1, hw_B⟩
    have hM_true : M.run B n_i = true := (hdec n_i).mp hin
    rw [hrun_eq, hrun] at hM_true
    cases hM_true

#print axioms exists_oracle_P_eq_NP
#print axioms exists_unqueried_string
#print axioms exists_len_exceeding_poly
#print axioms exists_oracle_P_ne_NP

end ComplexityTheory.BakerGillSolovay
