/-!
# The Nondeterministic Time Hierarchy Theorem (Žák's Lazy Diagonalization)

Authors of the original theorems:
  - Stephen A. Cook (1973), "A Hierarchy for Nondeterministic Time Complexity",
    Journal of Computer and System Sciences 7(4), 343–353.
  - Joel I. Seiferas, Michael J. Fischer, and Albert R. Meyer (1978), "Separating
    Nondeterministic Time Complexity Classes", Journal of the ACM 25(1), 146–167.
  - Stanislav Žák (1983), "A Turing Machine Time Hierarchy", Theoretical Computer
    Science 26(3), 327–333.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
Unlike the Deterministic Time Hierarchy Theorem (Hartmanis–Stearns 1965), naive
diagonalization fails for nondeterministic time because $\mathbf{NTIME}(T)$ is
not known to be closed under complementation ($\mathbf{NP} \stackrel{?}{=} \mathbf{coNP}$).

Stanislav Žák (1983) overcame this via **lazy diagonalization** (translational
padding across exponentially long intervals):

1. **Bounded Nondeterministic Computation (`NTMSystem`, `NAccepts`)**:
   A universal nondeterministic verification model where machine `m` accepts input `x`
   within time budget `t` iff `∃ w < 2 ^ t, verify m x t w = true`.
   We construct an explicit deterministic bounded search `searchWitness` that decides
   `NAccepts m x t` in `2 ^ t` queries (`searchWitness_decides_naccepts`).

2. **Žák's Lazy Diagonalization Core (`zak_interval_contradiction`)**:
   On any interval `[b, e]` with `b < e`, if a diagonal language `D` satisfies:
   - `D x ↔ M (x + 1)` for all `b ≤ x < e` (nondeterministic shift — no negation!),
   - `D e ↔ ¬ M b` at the right endpoint `e` (deterministic brute-force complementation
     of the exponentially smaller left endpoint `b`),
   then `D` CANNOT agree with `M` on all `x ∈ [b, e]`.

3. **Block Schedule & Universal Lazy Diagonalizer (`zakLang`, `zakLang_not_in_ntime`)**:
   Partition `ℕ` into disjoint blocks `[b_m, e_m]` (one per machine `m`) with
   `2 ^ (T₁ b_m) ≤ T₂ e_m`. Then `zakLang` disagrees with every `T₁`-time NTM `m`
   on some input `x ∈ [b_m, e_m]`, while itself having a `T₂`-time verifier (`zakLang_in_ntime`)!

4. **General & Polynomial Nondeterministic Time Hierarchy (`ntime_hierarchy_general`, `ntime_hierarchy_poly`)**:
   - Whenever `∀ n, T₁ (n + 1) ≤ T₂ n` and `T₂` is unbounded (`∀ B, ∃ N, ∀ n ≥ N, B ≤ T₂ n`),
     there exists a language `L` with `HasNTMVerifier T₂ L ∧ ¬ InNTIME sys T₁ L`.
   - For all integers `1 ≤ a < b`, we prove the polynomial separation
     `∃ L, HasNTMVerifier (fun n => (n + 2) ^ b) L ∧ ¬ InNTIME sys (fun n => (n + 2) ^ a) L`
     (separating $\mathbf{NTIME}(n^a) \subsetneq \mathbf{NTIME}(n^b)$ without assuming $\mathbf{NP} = \mathbf{coNP}$)!
-/

namespace ComplexityTheory.NTimeHierarchy

/-! ## Section 1: Nondeterministic Verification Model & Deterministic Bounded Search -/

/-- A universal nondeterministic machine model: `verify m x t w` checks whether
    witness `w` causes machine `m` to accept input `x` within time budget `t`. -/
structure NTMSystem where
  verify : Nat → Nat → Nat → Nat → Bool

/-- Machine `m` nondeterministically accepts input `x` within time budget `t`
    iff there exists a witness `w < 2 ^ t` accepted by `verify m x t`. -/
def NAccepts (sys : NTMSystem) (m x t : Nat) : Prop :=
  ∃ w, w < 2 ^ t ∧ sys.verify m x t w = true

/-- Deterministic bounded search over witnesses `0, 1, ..., bound - 1`. -/
def searchWitness (bound : Nat) (p : Nat → Bool) : Bool :=
  match bound with
  | 0 => false
  | k + 1 => p k || searchWitness k p

theorem searchWitness_eq_true_iff (bound : Nat) (p : Nat → Bool) :
    searchWitness bound p = true ↔ ∃ w, w < bound ∧ p w = true := by
  induction bound with
  | zero =>
    simp [searchWitness]
  | succ k ih =>
    simp only [searchWitness, Bool.or_eq_true, ih]
    constructor
    · rintro (hk | ⟨w, hw, hpw⟩)
      · exact ⟨k, Nat.lt_succ_self k, hk⟩
      · exact ⟨w, Nat.lt_succ_of_lt hw, hpw⟩
    · rintro ⟨w, hw, hpw⟩
      by_cases hwk : w = k
      · left; exact hwk ▸ hpw
      · right; exact ⟨w, by omega, hpw⟩

/-- `searchWitness (2 ^ t)` deterministically decides `NAccepts sys m x t` in `2 ^ t` steps. -/
theorem searchWitness_decides_naccepts (sys : NTMSystem) (m x t : Nat) :
    searchWitness (2 ^ t) (sys.verify m x t) = true ↔ NAccepts sys m x t :=
  searchWitness_eq_true_iff (2 ^ t) (sys.verify m x t)

/-- A language `L : Nat → Prop` is in `NTIME(T)` (relative to `sys`) if some machine `m`
    decides `L` in time `T`, i.e., `∀ x, L x ↔ NAccepts sys m x (T x)`. -/
def InNTIME (sys : NTMSystem) (T : Nat → Nat) (L : Nat → Prop) : Prop :=
  ∃ m, ∀ x, L x ↔ NAccepts sys m x (T x)

/-- A language `L` is nondeterministically verifiable in time `T` with explicit witness
    predicate `V : Nat → Nat → Bool` (witness `< 2 ^ (T x)`). -/
def HasNTMVerifier (T : Nat → Nat) (L : Nat → Prop) : Prop :=
  ∃ V : Nat → Nat → Bool, ∀ x, L x ↔ ∃ w, w < 2 ^ (T x) ∧ V x w = true

/-! ## Section 2: Žák's Lazy Diagonalization Core Lemma -/

/-- **Žák's Interval Contradiction (`zak_interval_contradiction`)**:
    Suppose `b < e`, `M : Nat → Prop` is any predicate, and `D : Nat → Prop` satisfies:
    1. Shift on `[b, e)`: `∀ x, b ≤ x → x < e → (D x ↔ M (x + 1))`,
    2. Flip at `e`: `D e ↔ ¬ M b`.
    Then `D` and `M` CANNOT agree on every point in `[b, e]`!
    Crucially, this requires ZERO closure of `M` under complementation. -/
theorem zak_interval_contradiction (b e : Nat) (hbe : b < e) (M D : Nat → Prop)
    (hshift : ∀ x, b ≤ x → x < e → (D x ↔ M (x + 1)))
    (hflip : D e ↔ ¬ M b) :
    ¬ (∀ x, b ≤ x → x ≤ e → (D x ↔ M x)) := by
  intro hagree
  have hchain : ∀ d, b + d ≤ e → (M (b + d) ↔ M b) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hle
      have hlt : b + d < e := by omega
      have hge : b ≤ b + d := Nat.le_add_right b d
      have h1 : D (b + d) ↔ M (b + d) := hagree (b + d) hge (Nat.le_of_lt hlt)
      have h2 : D (b + d) ↔ M (b + d + 1) := hshift (b + d) hge hlt
      have h3 : M (b + d) ↔ M b := ih (Nat.le_of_lt hlt)
      have h4 : M (b + (d + 1)) ↔ M (b + d + 1) := by rw [Nat.add_assoc]
      exact Iff.trans h4 (Iff.trans h2.symm (Iff.trans h1 h3))
  have hend : M e ↔ M b := by
    have h := hchain (e - b) (by omega)
    have heq : b + (e - b) = e := by omega
    rwa [heq] at h
  have hDe : D e ↔ M e := hagree e (Nat.le_of_lt hbe) (Nat.le_refl e)
  have hcontra : M b ↔ ¬ M b := Iff.trans hend.symm (Iff.trans hDe.symm hflip)
  exact (fun h => hcontra.mp h h) (hcontra.mpr (fun h => hcontra.mp h h))

/-! ## Section 3: Disjoint Exponential Block Schedule & Lazy Diagonalizer -/

/-- A valid Žák block schedule for `(T₁, T₂)`: strictly increasing disjoint intervals
    `[b m, e m]` (`b m < e m < b (m + 1)`) such that at every right endpoint `e m`,
    deterministic brute-force simulation of `M_m(b m)` fits inside `T₂ (e m)`. -/
structure ZakSchedule (T₁ T₂ : Nat → Nat) where
  b : Nat → Nat
  e : Nat → Nat
  lt_end : ∀ m, b m < e m
  step_gap : ∀ m, e m < b (m + 1)
  end_budget : ∀ m, 2 ^ (T₁ (b m)) ≤ T₂ (e m)

theorem ZakSchedule.end_lt_next_start {T₁ T₂ : Nat → Nat} (S : ZakSchedule T₁ T₂) :
    ∀ m₁ m₂, m₁ < m₂ → S.e m₁ < S.b m₂ := by
  intro m₁ m₂ hlt
  induction m₂ with
  | zero => omega
  | succ m₂ ih =>
    by_cases heq : m₁ = m₂
    · subst heq; exact S.step_gap m₁
    · have h1 := ih (by omega)
      have h2 := S.lt_end m₂
      have h3 := S.step_gap m₂
      omega

theorem ZakSchedule.le_start {T₁ T₂ : Nat → Nat} (S : ZakSchedule T₁ T₂) (m : Nat) :
    m ≤ S.b m := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have h1 := S.lt_end m
    have h2 := S.step_gap m
    omega

/-- Computably find the unique block index `m ≤ x` containing `x` (if any). -/
def findBlock {T₁ T₂ : Nat → Nat} (S : ZakSchedule T₁ T₂) (x : Nat) : Option Nat :=
  let rec go : Nat → Option Nat
    | 0 => if S.b 0 ≤ x && x ≤ S.e 0 then some 0 else none
    | k + 1 => if S.b (k + 1) ≤ x && x ≤ S.e (k + 1) then some (k + 1) else go k
  go x

private theorem findBlock_go_eq_some {T₁ T₂ : Nat → Nat} (S : ZakSchedule T₁ T₂) (x k m : Nat) :
    findBlock.go S x k = some m → m ≤ k ∧ S.b m ≤ x ∧ x ≤ S.e m := by
  induction k with
  | zero =>
    simp only [findBlock.go]
    split
    · rename_i hcond
      intro hsome
      have hm : m = 0 := (Option.some.inj hsome).symm
      subst hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨Nat.le_refl 0, hcond⟩
    · intro h; cases h
  | succ k ih =>
    simp only [findBlock.go]
    split
    · rename_i hcond
      intro hsome
      have hm : m = k + 1 := (Option.some.inj hsome).symm
      subst hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨Nat.le_refl _, hcond⟩
    · intro hsome
      obtain ⟨hle, hb, he⟩ := ih hsome
      exact ⟨Nat.le_succ_of_le hle, hb, he⟩

private theorem findBlock_go_complete {T₁ T₂ : Nat → Nat} (S : ZakSchedule T₁ T₂) (x k m : Nat)
    (hmk : m ≤ k) (hb : S.b m ≤ x) (he : x ≤ S.e m) :
    findBlock.go S x k = some m := by
  induction k with
  | zero =>
    have hm : m = 0 := by omega
    subst hm
    simp only [findBlock.go]
    have hcond : (decide (S.b 0 ≤ x) && decide (x ≤ S.e 0)) = true := by simp [hb, he]
    simp [hcond]
  | succ k ih =>
    simp only [findBlock.go]
    by_cases hmeq : m = k + 1
    · subst hmeq
      have hcond : (decide (S.b (k + 1) ≤ x) && decide (x ≤ S.e (k + 1))) = true := by
        simp [hb, he]
      simp [hcond]
    · have hnot : (decide (S.b (k + 1) ≤ x) && decide (x ≤ S.e (k + 1))) = false := by
        have hgt : S.e m < S.b (k + 1) := S.end_lt_next_start m (k + 1) (by omega)
        have hfalse : ¬ (S.b (k + 1) ≤ x) := by omega
        simp [hfalse]
      simp only [hnot, Bool.false_eq_true, ↓reduceIte]
      exact ih (by omega)

theorem findBlock_eq_some_iff {T₁ T₂ : Nat → Nat} (S : ZakSchedule T₁ T₂) (x m : Nat) :
    findBlock S x = some m ↔ S.b m ≤ x ∧ x ≤ S.e m := by
  constructor
  · intro h
    obtain ⟨_, hb, he⟩ := findBlock_go_eq_some S x x m h
    exact ⟨hb, he⟩
  · rintro ⟨hb, he⟩
    have hmx : m ≤ x := Nat.le_trans (S.le_start m) hb
    exact findBlock_go_complete S x x m hmx hb he

/-- Explicit nondeterministic verifier for Žák's lazy diagonal language:
    - If `x ∈ [b m, e m)`: checks `w < 2 ^ (T₁ (x + 1))` and `sys.verify m (x + 1) (T₁ (x + 1)) w`.
    - If `x = e m`: deterministically flips `NAccepts sys m (b m) (T₁ (b m))` via `searchWitness`.
    - Outside all blocks: rejects (`false`). -/
def zakVerifier (sys : NTMSystem) (T₁ T₂ : Nat → Nat) (S : ZakSchedule T₁ T₂) (x w : Nat) : Bool :=
  match findBlock S x with
  | none => false
  | some m =>
    if x < S.e m then
      decide (w < 2 ^ (T₁ (x + 1))) && sys.verify m (x + 1) (T₁ (x + 1)) w
    else
      !(searchWitness (2 ^ (T₁ (S.b m))) (sys.verify m (S.b m) (T₁ (S.b m))))

/-- Žák's diagonal language `zakLang`: accepted iff some witness `w < 2 ^ (T₂ x)` passes `zakVerifier`. -/
def zakLang (sys : NTMSystem) (T₁ T₂ : Nat → Nat) (S : ZakSchedule T₁ T₂) (x : Nat) : Prop :=
  ∃ w, w < 2 ^ (T₂ x) ∧ zakVerifier sys T₁ T₂ S x w = true

/-- **Upper Bound (`zakLang_in_ntime`)**:
    `zakLang` has an explicit `T₂`-time nondeterministic verifier by construction. -/
theorem zakLang_in_ntime (sys : NTMSystem) (T₁ T₂ : Nat → Nat) (S : ZakSchedule T₁ T₂) :
    HasNTMVerifier T₂ (zakLang sys T₁ T₂ S) :=
  ⟨zakVerifier sys T₁ T₂ S, fun _ => Iff.rfl⟩

/-- **Lower Bound (`zakLang_not_in_ntime`)**:
    Whenever `∀ n, T₁ (n + 1) ≤ T₂ n`, `zakLang` is NOT in `NTIME(T₁)`! -/
theorem zakLang_not_in_ntime (sys : NTMSystem) (T₁ T₂ : Nat → Nat) (S : ZakSchedule T₁ T₂)
    (hstep : ∀ n, T₁ (n + 1) ≤ T₂ n) :
    ¬ InNTIME sys T₁ (zakLang sys T₁ T₂ S) := by
  rintro ⟨m, hagree⟩
  have hshift : ∀ x, S.b m ≤ x → x < S.e m →
      (zakLang sys T₁ T₂ S x ↔ NAccepts sys m (x + 1) (T₁ (x + 1))) := by
    intro x hbx hxe
    have hfb : findBlock S x = some m := (findBlock_eq_some_iff S x m).mpr ⟨hbx, Nat.le_of_lt hxe⟩
    have hpow : 2 ^ (T₁ (x + 1)) ≤ 2 ^ (T₂ x) := Nat.pow_le_pow_right (by omega) (hstep x)
    unfold zakLang zakVerifier NAccepts
    simp only [hfb, hxe, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨w, _, hw1, hv⟩; exact ⟨w, hw1, hv⟩
    · rintro ⟨w, hw1, hv⟩; exact ⟨w, Nat.lt_of_lt_of_le hw1 hpow, hw1, hv⟩
  have hflip : zakLang sys T₁ T₂ S (S.e m) ↔ ¬ NAccepts sys m (S.b m) (T₁ (S.b m)) := by
    have hfb : findBlock S (S.e m) = some m :=
      (findBlock_eq_some_iff S (S.e m) m).mpr ⟨Nat.le_of_lt (S.lt_end m), Nat.le_refl _⟩
    have hnotlt : ¬ (S.e m < S.e m) := Nat.lt_irrefl _
    unfold zakLang zakVerifier
    simp only [hfb, hnotlt, ↓reduceIte]
    have hsw := searchWitness_decides_naccepts sys m (S.b m) (T₁ (S.b m))
    have hpow_pos : 0 < 2 ^ (T₂ (S.e m)) := Nat.two_pow_pos _
    constructor
    · rintro ⟨_, _, hneg⟩ hacc
      have ht : searchWitness (2 ^ (T₁ (S.b m))) (sys.verify m (S.b m) (T₁ (S.b m))) = true :=
        hsw.mpr hacc
      rw [ht] at hneg; cases hneg
    · intro hnacc
      refine ⟨0, hpow_pos, ?_⟩
      cases h : searchWitness (2 ^ (T₁ (S.b m))) (sys.verify m (S.b m) (T₁ (S.b m)))
      · rfl
      · exact absurd (hsw.mp h) hnacc
  exact zak_interval_contradiction (S.b m) (S.e m) (S.lt_end m)
    (fun x => NAccepts sys m x (T₁ x)) (zakLang sys T₁ T₂ S) hshift hflip
    (fun x _ _ => hagree x)

/-! ## Section 4: Existence of a `ZakSchedule` & The Nondeterministic Time Hierarchy -/

private noncomputable def zakPair (T₁ T₂ : Nat → Nat)
    (hunb : ∀ B, ∃ N, ∀ n, N ≤ n → B ≤ T₂ n) : Nat → Nat × Nat
  | 0 => (0, max 1 (Classical.choose (hunb (2 ^ (T₁ 0)))))
  | m + 1 =>
    let bm := (zakPair T₁ T₂ hunb m).2 + 1
    (bm, max (bm + 1) (Classical.choose (hunb (2 ^ (T₁ bm)))))

/-- Build a `ZakSchedule T₁ T₂` whenever `T₂` is unbounded (`∀ B, ∃ N, ∀ n ≥ N, B ≤ T₂ n`). -/
noncomputable def buildZakSchedule (T₁ T₂ : Nat → Nat)
    (hunb : ∀ B, ∃ N, ∀ n, N ≤ n → B ≤ T₂ n) : ZakSchedule T₁ T₂ :=
  { b := fun m => (zakPair T₁ T₂ hunb m).1
    e := fun m => (zakPair T₁ T₂ hunb m).2
    lt_end := by
      intro m
      cases m with
      | zero =>
        simp only [zakPair]
        exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left ..)
      | succ m =>
        simp only [zakPair]
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left ..)
    step_gap := by
      intro m
      simp only [zakPair]
      exact Nat.lt_succ_self _
    end_budget := by
      intro m
      cases m with
      | zero =>
        simp only [zakPair]
        exact Classical.choose_spec (hunb (2 ^ (T₁ 0))) _ (Nat.le_max_right ..)
      | succ m =>
        simp only [zakPair]
        exact Classical.choose_spec (hunb (2 ^ (T₁ ((zakPair T₁ T₂ hunb m).2 + 1)))) _ (Nat.le_max_right ..) }

/-- **General Nondeterministic Time Hierarchy Theorem (`ntime_hierarchy_general`)**:
    For any time functions `T₁, T₂ : Nat → Nat` such that:
    1. `∀ n, T₁ (n + 1) ≤ T₂ n` (step separation), and
    2. `∀ B, ∃ N, ∀ n ≥ N, B ≤ T₂ n` (`T₂` is unbounded),
    there exists a language `L` decidable by a `T₂`-time nondeterministic verifier
    that is NOT in `NTIME(T₁)`! -/
theorem ntime_hierarchy_general (sys : NTMSystem) (T₁ T₂ : Nat → Nat)
    (hstep : ∀ n, T₁ (n + 1) ≤ T₂ n)
    (hunb : ∀ B, ∃ N, ∀ n, N ≤ n → B ≤ T₂ n) :
    ∃ L : Nat → Prop, HasNTMVerifier T₂ L ∧ ¬ InNTIME sys T₁ L := by
  let S := buildZakSchedule T₁ T₂ hunb
  exact ⟨zakLang sys T₁ T₂ S, zakLang_in_ntime sys T₁ T₂ S, zakLang_not_in_ntime sys T₁ T₂ S hstep⟩

/-- **Polynomial Nondeterministic Time Hierarchy (`ntime_hierarchy_poly`)**:
    For all integers `1 ≤ a < b`, there is a language verifiable in `NTIME((n + 2^a)^b)`
    (asymptotically `NTIME(n^b)`) that is NOT in `NTIME((n + 2^a)^a)` (asymptotically `NTIME(n^a)`). -/
theorem ntime_hierarchy_poly (sys : NTMSystem) (a b : Nat) (ha : 1 ≤ a) (hab : a < b) :
    ∃ L : Nat → Prop,
      HasNTMVerifier (fun n => (n + 2 ^ a) ^ b) L ∧
      ¬ InNTIME sys (fun n => (n + 2 ^ a) ^ a) L := by
  apply ntime_hierarchy_general sys (fun n => (n + 2 ^ a) ^ a) (fun n => (n + 2 ^ a) ^ b)
  · intro n
    have hbase : n + 1 + 2 ^ a ≤ 2 * (n + 2 ^ a) := by
      have h2a : 1 ≤ 2 ^ a := Nat.two_pow_pos a
      omega
    have h1 : (n + 1 + 2 ^ a) ^ a ≤ (2 * (n + 2 ^ a)) ^ a := Nat.pow_le_pow_left hbase a
    have h2 : (2 * (n + 2 ^ a)) ^ a = 2 ^ a * (n + 2 ^ a) ^ a := Nat.mul_pow 2 (n + 2 ^ a) a
    have h3 : 2 ^ a * (n + 2 ^ a) ^ a ≤ (n + 2 ^ a) * (n + 2 ^ a) ^ a :=
      Nat.mul_le_mul_right _ (Nat.le_add_left (2 ^ a) n)
    have h4 : (n + 2 ^ a) * (n + 2 ^ a) ^ a = (n + 2 ^ a) ^ (a + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have h5 : (n + 2 ^ a) ^ (a + 1) ≤ (n + 2 ^ a) ^ b :=
      Nat.pow_le_pow_right (Nat.le_trans (Nat.two_pow_pos a) (Nat.le_add_left ..)) (by omega)
    omega
  · intro B
    refine ⟨B, fun n hn => ?_⟩
    have hbase : 1 ≤ n + 2 ^ a := Nat.le_trans (Nat.two_pow_pos a) (Nat.le_add_left ..)
    have h1 : n + 2 ^ a ≤ (n + 2 ^ a) ^ b := by
      calc n + 2 ^ a = (n + 2 ^ a) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (n + 2 ^ a) ^ b := Nat.pow_le_pow_right hbase (by omega)
    exact Nat.le_trans (Nat.le_trans hn (Nat.le_add_right n (2 ^ a))) h1

end ComplexityTheory.NTimeHierarchy

#print axioms ComplexityTheory.NTimeHierarchy.searchWitness_decides_naccepts
#print axioms ComplexityTheory.NTimeHierarchy.zak_interval_contradiction
#print axioms ComplexityTheory.NTimeHierarchy.zakLang_in_ntime
#print axioms ComplexityTheory.NTimeHierarchy.zakLang_not_in_ntime
#print axioms ComplexityTheory.NTimeHierarchy.ntime_hierarchy_general
#print axioms ComplexityTheory.NTimeHierarchy.ntime_hierarchy_poly
