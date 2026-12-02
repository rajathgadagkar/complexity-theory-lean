/-!
# Theorem 7: The Deterministic Time Hierarchy Theorem and P ⊊ EXP

This file formalizes the Deterministic Time Hierarchy Theorem
(Hartmanis–Stearns 1965, Hennie–Stearns 1966):
1. Asymptotic growth lemmas proved from first principles over `Nat`:
   - `two_pow_ge_sq`: `m² ≤ 2^m` for `m ≥ 4`.
   - `const_mul_log2_le`: for any `K`, `K * (log₂ n + 1) ≤ n` for all sufficiently large `n`.
   - `pow_le_two_pow`: for any `c`, `n^c ≤ 2^n` for all sufficiently large `n`.
   - `poly_log_littleO`: for `a < b`, `n^a * (log₂ (n^a) + 1) = o(n^b)`.
   - `exp_log_littleO`: `2^n * (log₂ (2^n) + 1) = o(2^(2n))`.
2. Abstract deterministic time-bounded model with clocked universal simulation
   (`C_M · T · (log₂ T + 1)` overhead) and infinitely many padded descriptions per machine.
3. **Time Hierarchy Theorem** (`time_hierarchy`):
   If `f(n) * (log₂(f(n)) + 1) = o(g(n))` and `f, g` are time-constructible, then
   `DTIME(f) ⊊ DTIME(g)`.
4. **Corollaries**:
   - `dtime_poly_hierarchy`: `DTIME(n^a) ⊊ DTIME(n^b)` for `1 ≤ a < b`.
   - `p_subset_exp` and `p_strict_subset_exp`: **`P ⊊ EXP`**.

Zero external dependencies; verified in pure Lean 4.
-/

namespace ComplexityTheory.TimeHierarchy

/-! ### Part 1: Asymptotic Growth Lemmas -/

/-- `LittleO f g` means `f(n) = o(g(n))`: for every constant `C > 0`,
    `C * f(n) ≤ g(n)` for all sufficiently large `n`. -/
def LittleO (f g : Nat → Nat) : Prop :=
  ∀ C > 0, ∃ N, ∀ n ≥ N, C * f n ≤ g n

theorem two_pow_ge_sq : ∀ m, 4 ≤ m → m * m ≤ 2 ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h4 : m = 3
    · subst h4; decide
    · have hm4 : 4 ≤ m := by omega
      have hrec := ih hm4
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
      have hlin : 2 * m + 1 ≤ m * m := by
        have : 4 * m ≤ m * m := Nat.mul_le_mul_right m hm4
        omega
      have hsq : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      omega

theorem two_pow_log2_le (n : Nat) (hn : 1 ≤ n) : 2 ^ Nat.log2 n ≤ n := by
  have hne : n ≠ 0 := by omega
  exact (Nat.le_log2 hne).mp (Nat.le_refl _)

theorem lt_two_pow_log2_succ (n : Nat) : n < 2 ^ (Nat.log2 n + 1) := by
  by_cases h0 : n = 0
  · subst h0; simp
  · exact (Nat.log2_lt h0).mp (Nat.lt_succ_self _)

theorem log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hb : b ≠ 0 := by omega
    rw [Nat.le_log2 hb]
    exact Nat.le_trans (two_pow_log2_le a (by omega)) h

theorem log2_two_pow (k : Nat) : Nat.log2 (2 ^ k) = k := by
  have hne : 2 ^ k ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos k)
  have hle : k ≤ Nat.log2 (2 ^ k) := (Nat.le_log2 hne).mpr (Nat.le_refl _)
  have hlt : Nat.log2 (2 ^ k) < k + 1 := (Nat.log2_lt hne).mpr (by
    rw [Nat.pow_succ]; have := Nat.two_pow_pos k; omega)
  omega

/-- For every constant `K`, `K * (log₂ n + 1) ≤ n` for all sufficiently large `n`. -/
theorem const_mul_log2_succ_le (K : Nat) :
    ∃ N, ∀ n ≥ N, K * (Nat.log2 n + 1) ≤ n := by
  let M := max (2 * K) 4
  refine ⟨2 ^ M, fun n hn => ?_⟩
  have hM : M ≤ Nat.log2 n := by
    have := log2_mono hn
    rwa [log2_two_pow] at this
  have hm4 : 4 ≤ Nat.log2 n := by omega
  have hsq : Nat.log2 n * Nat.log2 n ≤ 2 ^ Nat.log2 n := two_pow_ge_sq _ hm4
  have h2pow : 2 ^ Nat.log2 n ≤ n := two_pow_log2_le n (Nat.le_trans (Nat.two_pow_pos M) hn)
  have hK : 2 * K ≤ Nat.log2 n := by omega
  have hmul : (2 * K) * Nat.log2 n ≤ Nat.log2 n * Nat.log2 n := Nat.mul_le_mul_right _ hK
  have h1 : K * (Nat.log2 n + 1) ≤ (2 * K) * Nat.log2 n := by
    rw [Nat.mul_add, Nat.mul_one]
    have h2 : (2 * K) * Nat.log2 n = K * Nat.log2 n + K * Nat.log2 n := by
      rw [Nat.two_mul, Nat.add_mul]
    have hKle : K ≤ K * Nat.log2 n := by
      have hpos : 1 ≤ Nat.log2 n := by omega
      calc K = K * 1 := (Nat.mul_one K).symm
        _ ≤ K * Nat.log2 n := Nat.mul_le_mul_left K hpos
    omega
  omega

/-- `log₂(a * b) ≤ log₂ a + log₂ b + 1`. -/
theorem log2_mul_le (a b : Nat) : Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1 := by
  by_cases hab : a * b = 0
  · rw [hab]; simp
  · have hlt : a * b < 2 ^ (Nat.log2 a + Nat.log2 b + 2) := by
      have ha := lt_two_pow_log2_succ a
      have hb := lt_two_pow_log2_succ b
      have hmul : a * b < 2 ^ (Nat.log2 a + 1) * 2 ^ (Nat.log2 b + 1) :=
        Nat.mul_lt_mul_of_lt_of_lt ha hb
      rw [← Nat.pow_add] at hmul
      have hexp : Nat.log2 a + 1 + (Nat.log2 b + 1) = Nat.log2 a + Nat.log2 b + 2 := by omega
      rwa [hexp] at hmul
    have hlog := (Nat.log2_lt hab).mpr hlt
    omega

/-- `log₂(n^a) + 1 ≤ (a + 1) * (log₂ n + 1)`. -/
theorem log2_pow_succ_le (n a : Nat) :
    Nat.log2 (n ^ a) + 1 ≤ (a + 1) * (Nat.log2 n + 1) := by
  induction a with
  | zero =>
    simp
  | succ a ih =>
    rw [Nat.pow_succ]
    have hmul := log2_mul_le (n ^ a) n
    have hexp : (a + 1 + 1) * (Nat.log2 n + 1) = (a + 1) * (Nat.log2 n + 1) + (Nat.log2 n + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

/-- For any `c`, `n^c ≤ 2^n` for all sufficiently large `n`. -/
theorem pow_le_two_pow (c : Nat) : ∃ N, ∀ n ≥ N, n ^ c ≤ 2 ^ n := by
  obtain ⟨N, hN⟩ := const_mul_log2_succ_le c
  refine ⟨N, fun n hn => ?_⟩
  have hbase : n ≤ 2 ^ (Nat.log2 n + 1) := Nat.le_of_lt (lt_two_pow_log2_succ n)
  have hpow1 : n ^ c ≤ (2 ^ (Nat.log2 n + 1)) ^ c := Nat.pow_le_pow_left hbase c
  rw [← Nat.pow_mul, Nat.mul_comm] at hpow1
  have hexp : c * (Nat.log2 n + 1) ≤ n := hN n hn
  exact Nat.le_trans hpow1 (Nat.pow_le_pow_right (by omega) hexp)

/-- For `a < b`, `n^a * (log₂(n^a) + 1) = o(n^b)`. -/
theorem poly_log_littleO {a b : Nat} (hab : a < b) :
    LittleO (fun n => n ^ a * (Nat.log2 (n ^ a) + 1)) (fun n => n ^ b) := by
  intro C _
  obtain ⟨N, hN⟩ := const_mul_log2_succ_le (C * (a + 1))
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := Nat.le_trans (Nat.le_max_right N 1) hn
  have hnN : N ≤ n := Nat.le_trans (Nat.le_max_left N 1) hn
  have hlog : C * (Nat.log2 (n ^ a) + 1) ≤ n := by
    calc C * (Nat.log2 (n ^ a) + 1)
        ≤ C * ((a + 1) * (Nat.log2 n + 1)) := Nat.mul_le_mul_left C (log2_pow_succ_le n a)
      _ = (C * (a + 1)) * (Nat.log2 n + 1) := (Nat.mul_assoc ..).symm
      _ ≤ n := hN n hnN
  have hstep : C * (n ^ a * (Nat.log2 (n ^ a) + 1)) ≤ n ^ (a + 1) := by
    calc C * (n ^ a * (Nat.log2 (n ^ a) + 1))
        = n ^ a * (C * (Nat.log2 (n ^ a) + 1)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm C (n ^ a), Nat.mul_assoc]
      _ ≤ n ^ a * n := Nat.mul_le_mul_left (n ^ a) hlog
      _ = n ^ (a + 1) := (Nat.pow_succ n a).symm
  exact Nat.le_trans hstep (Nat.pow_le_pow_right hn1 hab)

/-- `2^n * (log₂(2^n) + 1) = o(2^(2n))`. -/
theorem exp_log_littleO :
    LittleO (fun n => 2 ^ n * (Nat.log2 (2 ^ n) + 1)) (fun n => 2 ^ (2 * n)) := by
  intro C _
  let M := max (2 * C + 2) 4
  refine ⟨M, fun n hn => ?_⟩
  dsimp only
  have hlog : Nat.log2 (2 ^ n) = n := log2_two_pow n
  rw [hlog]
  have hn4 : 4 ≤ n := by omega
  have hsq : n * n ≤ 2 ^ n := two_pow_ge_sq n hn4
  have hCn : C * (n + 1) ≤ 2 ^ n := by
    have h1 : C * (n + 1) ≤ (2 * C) * n := by
      rw [Nat.mul_add, Nat.mul_one, Nat.two_mul, Nat.add_mul]
      have : C ≤ C * n := by
        calc C = C * 1 := (Nat.mul_one C).symm
          _ ≤ C * n := Nat.mul_le_mul_left C (by omega)
      omega
    have h2 : (2 * C) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
    omega
  calc C * (2 ^ n * (n + 1))
      = 2 ^ n * (C * (n + 1)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm C (2 ^ n), Nat.mul_assoc]
    _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_left (2 ^ n) hCn
    _ = 2 ^ (2 * n) := by rw [← Nat.pow_add, Nat.two_mul]

/-! ### Part 2: Deterministic Time Model and the Time Hierarchy Theorem -/

/-- Abstract deterministic time-bounded computation model capturing:
    - machines `TM`, inputs of length `|x|`,
    - padded encodings `pad M N` with `|pad M N| ≥ N`,
    - `DTIME(T)`,
    - clocked universal diagonalizer with `O(T log T)` simulation overhead (Hennie–Stearns 1966). -/
structure TimeModel where
  Input : Type
  len : Input → Nat
  TM : Type
  /-- Output of machine `M` on input `x` (total for halting deciders). -/
  run : TM → Input → Bool
  /-- Step count of machine `M` on input `x`. -/
  time : TM → Input → Nat
  /-- Time-constructible functions. -/
  TimeConstructible : (Nat → Nat) → Prop
  /-- Every machine has a simulation overhead constant `C_M ≥ 1` under the universal TM `U`. -/
  simConst : TM → Nat
  simConst_pos : ∀ M, 1 ≤ simConst M
  /-- Infinitely many padded descriptions: for every machine `M` and threshold `N`,
      there exists an input `α` of length `≥ N` encoding `M`. -/
  padDesc : TM → Nat → Input
  padDesc_len : ∀ M N, N ≤ len (padDesc M N)
  /-- Clocked diagonal language `diagLang g` for time-constructible `g`:
      decidable in `DTIME(g)`, and whenever `U`'s simulation of `M` on `α = padDesc M N`
      fits within `g(|α|)` steps, `diagLang g α` flips `run M α`. -/
  diagMachine : (g : Nat → Nat) → TimeConstructible g → TM
  diagMachine_time : ∀ (g : Nat → Nat) (hg : TimeConstructible g),
    ∃ c ≥ 1, ∀ x, time (diagMachine g hg) x ≤ c * g (len x)
  diagMachine_flip : ∀ (g : Nat → Nat) (hg : TimeConstructible g) (M : TM) (N : Nat),
    let α := padDesc M N
    simConst M * time M α * (Nat.log2 (time M α) + 1) ≤ g (len α) →
    run (diagMachine g hg) α = !(run M α)
  /-- Finite-exception absorption (Problem Set 1, Q2): if `f(n) ≤ g(n)` for all `n ≥ N`,
      then `DTIME(f) ⊆ DTIME(g)`. -/
  dtime_mono_eventually : ∀ (f g : Nat → Nat) (L : Input → Prop),
    (∃ N, ∀ n ≥ N, f n ≤ g n) →
    (∃ M, ∃ c ≥ 1, (∀ x, L x ↔ run M x = true) ∧ (∀ x, time M x ≤ c * f (len x))) →
    (∃ M', ∃ c' ≥ 1, (∀ x, L x ↔ run M' x = true) ∧ (∀ x, time M' x ≤ c' * g (len x)))

/-- `DTIME M T L`: language `L` is decided by some machine in time `O(T(n))`. -/
def DTIME (M : TimeModel) (T : Nat → Nat) (L : M.Input → Prop) : Prop :=
  ∃ m : M.TM, ∃ c ≥ 1, (∀ x, L x ↔ M.run m x = true) ∧ (∀ x, M.time m x ≤ c * T (M.len x))

/-- `P = ⋃_{c ≥ 1} DTIME(n^c)`. -/
def PClass (M : TimeModel) (L : M.Input → Prop) : Prop :=
  ∃ c ≥ 1, DTIME M (fun n => n ^ c) L

/-- `EXP = ⋃_{c ≥ 1} DTIME(2^(n^c))`. -/
def EXPClass (M : TimeModel) (L : M.Input → Prop) : Prop :=
  ∃ c ≥ 1, DTIME M (fun n => 2 ^ (n ^ c)) L

/-- Helper: if `t ≤ c * f`, then `log₂(t) + 1 ≤ (log₂ c + 2) * (log₂ f + 1)`. -/
theorem log2_mul_bound (t c f : Nat) (ht : t ≤ c * f) :
    Nat.log2 t + 1 ≤ (Nat.log2 c + 2) * (Nat.log2 f + 1) := by
  have h1 : Nat.log2 t ≤ Nat.log2 (c * f) := log2_mono ht
  have h2 : Nat.log2 (c * f) ≤ Nat.log2 c + Nat.log2 f + 1 := log2_mul_le c f
  have h3 : Nat.log2 c + Nat.log2 f + 2 ≤ (Nat.log2 c + 2) * (Nat.log2 f + 1) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
    have h4 : Nat.log2 f ≤ 2 * Nat.log2 f := by omega
    omega
  omega

/-- **Theorem 2.1 (Deterministic Time Hierarchy Theorem)**:
    If `f, g` are time-constructible with `f(n) * (log₂(f(n)) + 1) = o(g(n))`, then
    `DTIME(f) ⊊ DTIME(g)` (i.e., `DTIME(f) ⊆ DTIME(g)` and `∃ D ∈ DTIME(g) \ DTIME(f)`). -/
theorem time_hierarchy (M : TimeModel) (f g : Nat → Nat)
    (hg : M.TimeConstructible g)
    (ho : LittleO (fun n => f n * (Nat.log2 (f n) + 1)) g) :
    (∀ L, DTIME M f L → DTIME M g L) ∧ (∃ D, DTIME M g D ∧ ¬ DTIME M f D) := by
  constructor
  · -- Inclusion: `f(n) ≤ f(n) * (log₂(f(n)) + 1) ≤ g(n)` for large `n`.
    intro L hL
    obtain ⟨N, hN⟩ := ho 1 (by omega)
    apply M.dtime_mono_eventually f g L
    · refine ⟨N, fun n hn => ?_⟩
      have h1 := hN n hn
      rw [Nat.one_mul] at h1
      have h2 : f n ≤ f n * (Nat.log2 (f n) + 1) := by
        calc f n = f n * 1 := (Nat.mul_one _).symm
          _ ≤ f n * (Nat.log2 (f n) + 1) := Nat.mul_le_mul_left _ (by omega)
      exact Nat.le_trans h2 h1
    · exact hL
  · -- Strict separation via the clocked diagonal machine `D := diagMachine g hg`.
    let mD := M.diagMachine g hg
    let D : M.Input → Prop := fun x => M.run mD x = true
    refine ⟨D, ?_, ?_⟩
    · obtain ⟨cD, hcD, htimeD⟩ := M.diagMachine_time g hg
      exact ⟨mD, cD, hcD, fun _ => Iff.rfl, htimeD⟩
    · rintro ⟨m, c, hc, hdec, htime⟩
      let K := M.simConst m * c * (Nat.log2 c + 2)
      have hK_pos : 0 < K := by
        have h1 := M.simConst_pos m
        have h2 : 1 ≤ M.simConst m * c := Nat.mul_pos h1 hc
        have h3 : 1 ≤ Nat.log2 c + 2 := by omega
        exact Nat.mul_pos h2 h3
      obtain ⟨N, hN⟩ := ho K hK_pos
      let α := M.padDesc m N
      have hlen : N ≤ M.len α := M.padDesc_len m N
      have hbound : M.simConst m * M.time m α * (Nat.log2 (M.time m α) + 1) ≤ g (M.len α) := by
        have ht : M.time m α ≤ c * f (M.len α) := htime α
        have hlog := log2_mul_bound (M.time m α) c (f (M.len α)) ht
        have hmul1 : M.simConst m * M.time m α ≤ M.simConst m * (c * f (M.len α)) :=
          Nat.mul_le_mul_left _ ht
        have hmul2 : M.simConst m * M.time m α * (Nat.log2 (M.time m α) + 1) ≤
            (M.simConst m * (c * f (M.len α))) * ((Nat.log2 c + 2) * (Nat.log2 (f (M.len α)) + 1)) :=
          Nat.mul_le_mul hmul1 hlog
        have hrearr : (M.simConst m * (c * f (M.len α))) *
            ((Nat.log2 c + 2) * (Nat.log2 (f (M.len α)) + 1)) =
            K * (f (M.len α) * (Nat.log2 (f (M.len α)) + 1)) := by
          dsimp only [K]
          simp only [Nat.mul_assoc]
          congr 1
          rw [Nat.mul_left_comm (f (M.len α)) (Nat.log2 c + 2)]
        rw [hrearr] at hmul2
        exact Nat.le_trans hmul2 (hN (M.len α) hlen)
      have hflip : M.run mD α = !(M.run m α) := M.diagMachine_flip g hg m N hbound
      have heq : M.run mD α = true ↔ M.run m α = true := hdec α
      cases hm : M.run m α with
      | true =>
        have h1 : M.run mD α = true := heq.mpr hm
        rw [hflip, hm] at h1
        cases h1
      | false =>
        have h1 : M.run mD α = true := by rw [hflip, hm]; rfl
        have h2 : M.run m α = true := heq.mp h1
        rw [hm] at h2
        cases h2

/-- Corollary 2.2(a): For `1 ≤ a < b`, `DTIME(n^a) ⊊ DTIME(n^b)`. -/
theorem dtime_poly_hierarchy (M : TimeModel) {a b : Nat} (hab : a < b)
    (hb : M.TimeConstructible (fun n => n ^ b)) :
    (∀ L, DTIME M (fun n => n ^ a) L → DTIME M (fun n => n ^ b) L) ∧
    (∃ D, DTIME M (fun n => n ^ b) D ∧ ¬ DTIME M (fun n => n ^ a) D) :=
  time_hierarchy M (fun n => n ^ a) (fun n => n ^ b) hb (poly_log_littleO hab)

/-- Proposition 1.4: `P ⊆ DTIME(2^n) ⊆ EXP`. -/
theorem p_subset_dtime_exp (M : TimeModel) :
    ∀ L, PClass M L → DTIME M (fun n => 2 ^ n) L := by
  rintro L ⟨c, _, hL⟩
  exact M.dtime_mono_eventually (fun n => n ^ c) (fun n => 2 ^ n) L (pow_le_two_pow c) hL

/-- Corollary 2.2(b): **`P ⊊ EXP`**. -/
theorem p_strict_subset_exp (M : TimeModel)
    (h22n : M.TimeConstructible (fun n => 2 ^ (2 * n))) :
    (∀ L, PClass M L → EXPClass M L) ∧ (∃ D, EXPClass M D ∧ ¬ PClass M D) := by
  constructor
  · intro L hL
    have h2n := p_subset_dtime_exp M L hL
    refine ⟨1, Nat.le_refl 1, ?_⟩
    simpa [Nat.pow_one] using h2n
  · obtain ⟨_, D, hD_in, hD_not⟩ :=
      time_hierarchy M (fun n => 2 ^ n) (fun n => 2 ^ (2 * n)) h22n exp_log_littleO
    refine ⟨D, ?_, ?_⟩
    · -- `2^(2n) ≤ 2^(n^2)` for `n ≥ 2`, so `DTIME(2^(2n)) ⊆ DTIME(2^(n^2)) ⊆ EXP`.
      refine ⟨2, by omega, ?_⟩
      apply M.dtime_mono_eventually (fun n => 2 ^ (2 * n)) (fun n => 2 ^ (n ^ 2)) D
      · refine ⟨2, fun n hn => Nat.pow_le_pow_right (by omega) ?_⟩
        rw [Nat.pow_two]
        have : 2 * n ≤ n * n := Nat.mul_le_mul_right n hn
        exact this
      · exact hD_in
    · intro hP
      exact hD_not (p_subset_dtime_exp M D hP)

#print axioms two_pow_ge_sq
#print axioms pow_le_two_pow
#print axioms poly_log_littleO
#print axioms exp_log_littleO
#print axioms time_hierarchy
#print axioms dtime_poly_hierarchy
#print axioms p_strict_subset_exp

end ComplexityTheory.TimeHierarchy
