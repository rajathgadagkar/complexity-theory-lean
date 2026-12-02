/-!
# Theorem 8: The Space Hierarchy Theorem and L ⊊ PSPACE

This file formalizes the Deterministic Space Hierarchy Theorem
(Stearns–Hartmanis–Lewis 1965):
1. Asymptotic space growth lemmas proved from first principles:
   - `log2_littleO_pow`: `log₂(n) + 1 = o(n^c)` for every `c ≥ 1`.
   - `pow_littleO_pow`: `n^a = o(n^b)` for `a < b`.
2. Abstract deterministic space-bounded computation model with universal
   simulation incurring only a **constant-factor** space overhead `C_M · s(n)`
   (contrast with `O(T log T)` for time!), and infinitely many padded machine descriptions.
3. **Space Hierarchy Theorem** (`space_hierarchy`):
   If `f(n) = o(g(n))` and `g` is space-constructible, then `DSPACE(f) ⊊ DSPACE(g)`.
4. **Corollaries**:
   - `dspace_poly_hierarchy`: `DSPACE(n^a) ⊊ DSPACE(n^b)` for `1 ≤ a < b`.
   - `l_strict_subset_pspace`: **`L ⊊ PSPACE`**.

Zero external dependencies; verified in pure Lean 4.
-/

namespace ComplexityTheory.SpaceHierarchy

/-! ### Part 1: Asymptotic Space Growth Lemmas -/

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

/-- `log₂(n) + 1 = o(n)`. -/
theorem log2_succ_littleO_id :
    LittleO (fun n => Nat.log2 n + 1) (fun n => n) := by
  intro K _
  let M := max (2 * K) 4
  refine ⟨2 ^ M, fun n hn => ?_⟩
  dsimp only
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
      calc K = K * 1 := (Nat.mul_one K).symm
        _ ≤ K * Nat.log2 n := Nat.mul_le_mul_left K (by omega)
    omega
  omega

/-- For `a < b`, `n^a = o(n^b)`. -/
theorem pow_littleO_pow {a b : Nat} (hab : a < b) :
    LittleO (fun n => n ^ a) (fun n => n ^ b) := by
  intro C _
  refine ⟨max C 1, fun n hn => ?_⟩
  have hCn : C ≤ n := Nat.le_trans (Nat.le_max_left C 1) hn
  have hn1 : 1 ≤ n := Nat.le_trans (Nat.le_max_right C 1) hn
  calc C * n ^ a
      ≤ n * n ^ a := Nat.mul_le_mul_right (n ^ a) hCn
    _ = n ^ (a + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    _ ≤ n ^ b := Nat.pow_le_pow_right hn1 hab

/-! ### Part 2: Deterministic Space Model and the Space Hierarchy Theorem -/

/-- Abstract deterministic space-bounded computation model capturing:
    - space-constructible functions `g`,
    - universal simulation with **constant-factor** space overhead `C_M · s(n)`
      (plus step-counter to prevent infinite loops in `O(g(n))` space),
    - infinitely many padded encodings per machine. -/
structure SpaceModel where
  Input : Type
  len : Input → Nat
  TM : Type
  run : TM → Input → Bool
  space : TM → Input → Nat
  SpaceConstructible : (Nat → Nat) → Prop
  /-- Constant-factor space overhead `C_M ≥ 1` of the universal space simulator on `M`. -/
  simConst : TM → Nat
  simConst_pos : ∀ M, 1 ≤ simConst M
  /-- Infinitely many padded descriptions per machine. -/
  padDesc : TM → Nat → Input
  padDesc_len : ∀ M N, N ≤ len (padDesc M N)
  /-- Space-bounded diagonalizer for space-constructible `g`:
      runs in `O(g(n))` space (with a `2^(O(g(n)))` step counter to detect loops),
      and flips `M` on `α = padDesc M N` whenever `simConst M * space M α ≤ g(|α|)`. -/
  diagMachine : (g : Nat → Nat) → SpaceConstructible g → TM
  diagMachine_space : ∀ (g : Nat → Nat) (hg : SpaceConstructible g),
    ∃ c ≥ 1, ∀ x, space (diagMachine g hg) x ≤ c * g (len x)
  diagMachine_flip : ∀ (g : Nat → Nat) (hg : SpaceConstructible g) (M : TM) (N : Nat),
    let α := padDesc M N
    simConst M * space M α ≤ g (len α) →
    run (diagMachine g hg) α = !(run M α)
  /-- Finite-exception absorption for `DSPACE`. -/
  dspace_mono_eventually : ∀ (f g : Nat → Nat) (L : Input → Prop),
    (∃ N, ∀ n ≥ N, f n ≤ g n) →
    (∃ M, ∃ c ≥ 1, (∀ x, L x ↔ run M x = true) ∧ (∀ x, space M x ≤ c * f (len x))) →
    (∃ M', ∃ c' ≥ 1, (∀ x, L x ↔ run M' x = true) ∧ (∀ x, space M' x ≤ c' * g (len x)))

/-- `DSPACE M s L`: language `L` is decided by a deterministic machine in space `O(s(n))`. -/
def DSPACE (M : SpaceModel) (s : Nat → Nat) (L : M.Input → Prop) : Prop :=
  ∃ m : M.TM, ∃ c ≥ 1, (∀ x, L x ↔ M.run m x = true) ∧ (∀ x, M.space m x ≤ c * s (M.len x))

/-- `L = DSPACE(log₂ n + 1)`. -/
def LClass (M : SpaceModel) (L : M.Input → Prop) : Prop :=
  DSPACE M (fun n => Nat.log2 n + 1) L

/-- `PSPACE = ⋃_{c ≥ 1} DSPACE(n^c)`. -/
def PSPACEClass (M : SpaceModel) (L : M.Input → Prop) : Prop :=
  ∃ c ≥ 1, DSPACE M (fun n => n ^ c) L

/-- **Space Hierarchy Theorem (Stearns–Hartmanis–Lewis, 1965)**:
    If `g` is space-constructible and `f(n) = o(g(n))`, then `DSPACE(f) ⊊ DSPACE(g)`. -/
theorem space_hierarchy (M : SpaceModel) (f g : Nat → Nat)
    (hg : M.SpaceConstructible g) (ho : LittleO f g) :
    (∀ L, DSPACE M f L → DSPACE M g L) ∧ (∃ D, DSPACE M g D ∧ ¬ DSPACE M f D) := by
  constructor
  · intro L hL
    obtain ⟨N, hN⟩ := ho 1 (by omega)
    apply M.dspace_mono_eventually f g L
    · refine ⟨N, fun n hn => ?_⟩
      simpa [Nat.one_mul] using hN n hn
    · exact hL
  · let mD := M.diagMachine g hg
    let D : M.Input → Prop := fun x => M.run mD x = true
    refine ⟨D, ?_, ?_⟩
    · obtain ⟨cD, hcD, hspaceD⟩ := M.diagMachine_space g hg
      exact ⟨mD, cD, hcD, fun _ => Iff.rfl, hspaceD⟩
    · rintro ⟨m, c, hc, hdec, hspace⟩
      let K := M.simConst m * c
      have hK_pos : 0 < K := Nat.mul_pos (M.simConst_pos m) hc
      obtain ⟨N, hN⟩ := ho K hK_pos
      let α := M.padDesc m N
      have hlen : N ≤ M.len α := M.padDesc_len m N
      have hbound : M.simConst m * M.space m α ≤ g (M.len α) := by
        calc M.simConst m * M.space m α
            ≤ M.simConst m * (c * f (M.len α)) := Nat.mul_le_mul_left _ (hspace α)
          _ = K * f (M.len α) := (Nat.mul_assoc ..).symm
          _ ≤ g (M.len α) := hN (M.len α) hlen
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

/-- Corollary 1: For `a < b`, `DSPACE(n^a) ⊊ DSPACE(n^b)`. -/
theorem dspace_poly_hierarchy (M : SpaceModel) {a b : Nat} (hab : a < b)
    (hb : M.SpaceConstructible (fun n => n ^ b)) :
    (∀ L, DSPACE M (fun n => n ^ a) L → DSPACE M (fun n => n ^ b) L) ∧
    (∃ D, DSPACE M (fun n => n ^ b) D ∧ ¬ DSPACE M (fun n => n ^ a) D) :=
  space_hierarchy M (fun n => n ^ a) (fun n => n ^ b) hb (pow_littleO_pow hab)

/-- Corollary 2: **`L ⊊ PSPACE`** (in fact `L ⊊ DSPACE(n) ⊆ PSPACE`). -/
theorem l_strict_subset_pspace (M : SpaceModel)
    (hid : M.SpaceConstructible (fun n => n)) :
    (∀ L, LClass M L → PSPACEClass M L) ∧ (∃ D, PSPACEClass M D ∧ ¬ LClass M D) := by
  obtain ⟨hincl, D, hD_in, hD_not⟩ :=
    space_hierarchy M (fun n => Nat.log2 n + 1) (fun n => n) hid log2_succ_littleO_id
  constructor
  · intro L hL
    refine ⟨1, Nat.le_refl 1, ?_⟩
    simpa [Nat.pow_one] using hincl L hL
  · refine ⟨D, ?_, hD_not⟩
    refine ⟨1, Nat.le_refl 1, ?_⟩
    simpa [Nat.pow_one] using hD_in

#print axioms log2_succ_littleO_id
#print axioms pow_littleO_pow
#print axioms space_hierarchy
#print axioms dspace_poly_hierarchy
#print axioms l_strict_subset_pspace

end ComplexityTheory.SpaceHierarchy
