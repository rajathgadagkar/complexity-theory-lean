/-!
# The Erdős–Rado Sunflower Lemma & Monotone Approximation Framework

Authors of the original theorems:
  - Paul Erdős and Richard Rado (1960), "Intersection Theorems for Systems of Sets",
    Journal of the London Mathematical Society 35(1), 85–90.
  - Alexander A. Razborov (1985), "Lower Bounds for the Monotone Complexity of Some
    Boolean Functions", Doklady Akademii Nauk SSSR 281, 798–801.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
We formalize the Erdős–Rado Sunflower Lemma (the combinatorial engine behind
Razborov's super-polynomial monotone circuit lower bound for $\mathrm{CLIQUE}$)
together with Razborov's gate-by-gate approximation error bound:

1. **Extensionally Distinct Families & Sunflowers (`SetDistinct`, `IsSunflower`)**:
   Two finite sets (represented as `List α`) are extensionally distinct (`SetNe A B`)
   if `∃ z, (z ∈ A) ≠ (z ∈ B)`. A family `F` is `SetDistinct` when `F.Pairwise SetNe`
   (which implies `F.Nodup` and guarantees that element erasure `A ↦ A.erase x₀`
   is injective on sets containing `x₀`).
   A `p`-petal sunflower with core `C` is a `SetDistinct` list `S` of `p` sets
   such that every pair of distinct petals `A ≠ B ∈ S` has exact intersection `C`:
   `∀ x, (x ∈ A ∧ x ∈ B) ↔ x ∈ C`.

2. **The Erdős–Rado Sunflower Lemma (`erdos_rado_sunflower`)**:
   For every `k : Nat`, `p ≥ 2`, and every `SetDistinct` family `F` of duplicate-free
   finite sets of cardinality `≤ k` satisfying `fact k * (p - 1) ^ k < F.length`,
   `F` contains a `p`-petal sunflower.
   Proved by induction on `k` via greedy maximal pairwise-disjoint subfamilies
   and the finite Pigeonhole Principle.

3. **Razborov's Method of Approximations Error Accumulation (`razborov_approximation_bound`)**:
   If a monotone circuit of `s` gates is approximated gate-by-gate with at most `E`
   error inputs introduced at each gate, then the final approximator disagrees with
   the circuit on at most `s * E` inputs.
-/

namespace ComplexityTheory.SunflowerMonotone

/-! ## Section 1: Factorial, Extensional Set Distinctness, and Pigeonhole Helpers -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Two finite sets (represented as `List α`) are extensionally distinct. -/
def SetNe {α : Type} (A B : List α) : Prop :=
  ∃ z, (z ∈ A) ≠ (z ∈ B)

theorem setNe_symm {α : Type} {A B : List α} (h : SetNe A B) : SetNe B A := by
  rcases h with ⟨z, hz⟩
  exact ⟨z, Ne.symm hz⟩

theorem setNe_ne {α : Type} {A B : List α} (h : SetNe A B) : A ≠ B := by
  intro heq; subst heq; rcases h with ⟨z, hz⟩; exact hz rfl

/-- A family `F` of finite sets is extensionally duplicate-free. -/
def SetDistinct {α : Type} (F : List (List α)) : Prop :=
  F.Pairwise SetNe

theorem setDistinct_nodup {α : Type} {F : List (List α)} (h : SetDistinct F) : F.Nodup :=
  List.Pairwise.imp setNe_ne h

theorem setDistinct_filter {α : Type} {F : List (List α)} (p : List α → Bool) (h : SetDistinct F) :
    SetDistinct (F.filter p) :=
  List.Pairwise.filter p h

theorem setDistinct_take {α : Type} {F : List (List α)} (n : Nat) (h : SetDistinct F) :
    SetDistinct (F.take n) :=
  List.Pairwise.take h

/-- Two finite sets are disjoint. -/
def DisjointSets {α : Type} (A B : List α) : Prop :=
  ∀ x, x ∈ A → x ∉ B

/-- A `p`-petal sunflower with core `C`: `S` is an extensionally distinct list of `p`
    sets whose pairwise intersections all equal `C`. -/
def IsSunflower {α : Type} (p : Nat) (S : List (List α)) (C : List α) : Prop :=
  SetDistinct S ∧ S.length = p ∧
    ∀ A ∈ S, ∀ B ∈ S, A ≠ B → ∀ x, (x ∈ A ∧ x ∈ B) ↔ x ∈ C

/-- Greedily extract a maximal pairwise-disjoint subfamily from `F`. -/
def greedyDisjoint {α : Type} [DecidableEq α] : List (List α) → List (List α)
  | [] => []
  | A :: rest =>
    let D := greedyDisjoint rest
    if D.all (fun B => A.all (fun x => !(B.elem x))) then A :: D else D

theorem greedyDisjoint_sub {α : Type} [DecidableEq α] (F : List (List α)) :
    ∀ A ∈ greedyDisjoint F, A ∈ F := by
  induction F with
  | nil => intro _ h; cases h
  | cons A rest ih =>
    intro X hX
    simp only [greedyDisjoint] at hX
    split at hX
    · rcases List.mem_cons.mp hX with rfl | hmem
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih X hmem)
    · exact List.mem_cons_of_mem _ (ih X hX)

theorem greedyDisjoint_setDistinct {α : Type} [DecidableEq α] (F : List (List α))
    (h : SetDistinct F) : SetDistinct (greedyDisjoint F) := by
  induction F with
  | nil => simp [SetDistinct, greedyDisjoint]
  | cons A rest ih =>
    obtain ⟨hA, hrest⟩ := List.pairwise_cons.mp h
    simp only [greedyDisjoint]
    split
    · exact List.pairwise_cons.mpr ⟨fun B hB => hA B (greedyDisjoint_sub rest B hB), ih hrest⟩
    · exact ih hrest

theorem greedyDisjoint_pairwise {α : Type} [DecidableEq α] (F : List (List α)) :
    ∀ A ∈ greedyDisjoint F, ∀ B ∈ greedyDisjoint F, A ≠ B → DisjointSets A B := by
  induction F with
  | nil => intro _ h; cases h
  | cons A rest ih =>
    intro X hX Y hY hne
    simp only [greedyDisjoint] at hX hY
    split at hX <;> split at hY
    · rename_i hall _
      have hdisjA : ∀ B ∈ greedyDisjoint rest, DisjointSets A B := by
        intro B hB x hxA hxB
        have h1 := List.all_eq_true.mp hall B hB
        have h2 := List.all_eq_true.mp h1 x hxA
        simp [hxB] at h2
      rcases List.mem_cons.mp hX with rfl | hXm
      · rcases List.mem_cons.mp hY with rfl | hYm
        · exact absurd rfl hne
        · exact hdisjA Y hYm
      · rcases List.mem_cons.mp hY with rfl | hYm
        · intro x hxX hxA; exact hdisjA X hXm x hxA hxX
        · exact ih X hXm Y hYm hne
    · contradiction
    · contradiction
    · exact ih X hX Y hY hne

theorem greedyDisjoint_maximal_nonempty {α : Type} [DecidableEq α] (F : List (List α))
    (hne : ∀ A ∈ F, A ≠ []) :
    ∀ A ∈ F, ∃ B ∈ greedyDisjoint F, ∃ x, x ∈ A ∧ x ∈ B := by
  induction F with
  | nil => intro _ h; cases h
  | cons A rest ih =>
    intro X hX
    simp only [greedyDisjoint]
    split
    · rcases List.mem_cons.mp hX with rfl | hXm
      · cases hA : X with
        | nil => exact absurd hA (hne X (List.mem_cons_self ..))
        | cons x0 xs0 =>
          exact ⟨x0 :: xs0, List.mem_cons_self .., x0, List.mem_cons_self .., List.mem_cons_self ..⟩
      · obtain ⟨B, hB, x, hxX, hxB⟩ := ih (fun Z hZ => hne Z (List.mem_cons_of_mem _ hZ)) X hXm
        exact ⟨B, List.mem_cons_of_mem _ hB, x, hxX, hxB⟩
    · rename_i hnot
      rcases List.mem_cons.mp hX with rfl | hXm
      · have hfalse : (greedyDisjoint rest).all (fun B => X.all (fun x => !(B.elem x))) = false := by
          cases h : (greedyDisjoint rest).all (fun B => X.all (fun x => !(B.elem x)))
          · rfl
          · exact absurd h hnot
        have hex : ∃ B ∈ greedyDisjoint rest, X.all (fun x => !(B.elem x)) = false := by
          apply Classical.byContradiction
          intro hno
          have hall : (greedyDisjoint rest).all (fun B => X.all (fun x => !(B.elem x))) = true := by
            apply List.all_eq_true.mpr
            intro B hB
            cases h : X.all (fun x => !(B.elem x))
            · exact absurd ⟨B, hB, h⟩ hno
            · rfl
          rw [hall] at hfalse; cases hfalse
        rcases hex with ⟨B, hB, hXf⟩
        have hex_x : ∃ x ∈ X, x ∈ B := by
          apply Classical.byContradiction
          intro hno
          have hall : X.all (fun x => !(B.elem x)) = true := by
            apply List.all_eq_true.mpr
            intro x hx
            have hnotB : x ∉ B := fun h => hno ⟨x, hx, h⟩
            simp [hnotB]
          rw [hall] at hXf; cases hXf
        rcases hex_x with ⟨x, hxX, hxB⟩
        exact ⟨B, hB, x, hxX, hxB⟩
      · exact ih (fun Z hZ => hne Z (List.mem_cons_of_mem _ hZ)) X hXm

def sumNat {α : Type} (ls : List α) (f : α → Nat) : Nat :=
  ls.foldl (fun acc x => acc + f x) 0

private theorem foldl_sumNat_shift {α : Type} (ls : List α) (f : α → Nat) (init : Nat) :
    ls.foldl (fun acc x => acc + f x) init = init + sumNat ls f := by
  induction ls generalizing init with
  | nil => simp [sumNat]
  | cons x xs ih =>
    simp only [sumNat, List.foldl_cons, Nat.zero_add] at ih ⊢
    rw [ih (init + f x), ih (f x)]; omega

theorem sumNat_nil {α : Type} (f : α → Nat) : sumNat [] f = 0 := rfl

theorem sumNat_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    sumNat (x :: xs) f = f x + sumNat xs f := by
  simp only [sumNat, List.foldl_cons, Nat.zero_add]
  exact foldl_sumNat_shift xs f (f x)

theorem sumNat_le {α : Type} (ls : List α) (f g : α → Nat) (h : ∀ x ∈ ls, f x ≤ g x) :
    sumNat ls f ≤ sumNat ls g := by
  induction ls with
  | nil => simp [sumNat_nil]
  | cons x xs ih =>
    rw [sumNat_cons, sumNat_cons]
    have := h x (List.mem_cons_self ..)
    have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem sumNat_const {α : Type} (ls : List α) (c : Nat) :
    sumNat ls (fun _ => c) = ls.length * c := by
  induction ls with
  | nil => simp [sumNat_nil]
  | cons _ xs ih => rw [sumNat_cons, ih, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

/-- Pigeonhole over a hitting set `U`: if every `A ∈ F` hits some `x ∈ U` and
    `U.length * M < F.length`, then some `x ∈ U` lies in strictly more than `M` sets of `F`. -/
theorem pigeonhole_hitting_set {α : Type} [DecidableEq α]
    (F : List (List α)) (U : List α) (M : Nat)
    (hhit : ∀ A ∈ F, ∃ x ∈ U, x ∈ A) (hbig : U.length * M < F.length) :
    ∃ x ∈ U, M < (F.filter (fun A => A.elem x)).length := by
  have hsum_gen : ∀ (G : List (List α)), (∀ A ∈ G, ∃ x ∈ U, x ∈ A) →
      G.length ≤ sumNat U (fun x => (G.filter (fun A => A.elem x)).length) := by
    intro G
    induction G with
    | nil => intro _; simp
    | cons A rest ih =>
      intro hhitG
      obtain ⟨x₀, hx₀U, hx₀A⟩ := hhitG A (List.mem_cons_self ..)
      have hrec := ih (fun B hB => hhitG B (List.mem_cons_of_mem _ hB))
      have hstep : sumNat U (fun x => (rest.filter (fun B => B.elem x)).length) + 1 ≤
          sumNat U (fun x => ((A :: rest).filter (fun B => B.elem x)).length) := by
        have hgen : ∀ (ls : List α), x₀ ∈ ls →
            sumNat ls (fun x => (rest.filter (fun B => B.elem x)).length) + 1 ≤
            sumNat ls (fun x => ((A :: rest).filter (fun B => B.elem x)).length) := by
          intro ls
          induction ls with
          | nil => intro h; cases h
          | cons y ys ihy =>
            intro hmem
            rw [sumNat_cons, sumNat_cons]
            have hle_tail : sumNat ys (fun x => (rest.filter (fun B => B.elem x)).length) ≤
                sumNat ys (fun x => ((A :: rest).filter (fun B => B.elem x)).length) := by
              apply sumNat_le ys; intro z _
              rw [List.filter_cons]; cases A.elem z <;> simp
            rcases List.mem_cons.mp hmem with rfl | hm
            · rw [List.filter_cons]
              have hx0e : A.elem x₀ = true := List.elem_eq_true_of_mem hx₀A
              rw [hx0e]; simp only [↓reduceIte, List.length_cons]; omega
            · have hrec_y := ihy hm
              rw [List.filter_cons]
              cases A.elem y <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
        exact hgen U hx₀U
      rw [List.length_cons]; exact Nat.le_trans (Nat.add_le_add_right hrec 1) hstep
  have hsum : F.length ≤ sumNat U (fun x => (F.filter (fun A => A.elem x)).length) := hsum_gen F hhit
  apply Classical.byContradiction
  intro hno
  have hall : ∀ x ∈ U, (F.filter (fun A => A.elem x)).length ≤ M := by
    intro x hx
    apply Classical.byContradiction
    intro hgt; exact hno ⟨x, hx, by omega⟩
  have hle : sumNat U (fun x => (F.filter (fun A => A.elem x)).length) ≤ U.length * M := by
    calc sumNat U (fun x => (F.filter (fun A => A.elem x)).length)
        ≤ sumNat U (fun _ => M) := sumNat_le U _ _ hall
      _ = U.length * M := sumNat_const U M
  omega

/-- Helper: erasing `x₀` from a `Nodup` list removes `x₀` and preserves all other elements. -/
theorem mem_erase_of_nodup {α : Type} [DecidableEq α] {A : List α} (hnd : A.Nodup) (x₀ z : α) :
    z ∈ A.erase x₀ ↔ z ≠ x₀ ∧ z ∈ A := by
  exact List.Nodup.mem_erase_iff hnd

/-- Helper: erasing `x₀` preserves `SetDistinct` on families of `Nodup` sets containing `x₀`. -/
theorem setDistinct_map_erase {α : Type} [DecidableEq α] (F₀ : List (List α)) (x₀ : α)
    (hdist : SetDistinct F₀) (hmem : ∀ A ∈ F₀, A.Nodup ∧ x₀ ∈ A) :
    SetDistinct (F₀.map (fun A => A.erase x₀)) := by
  induction F₀ with
  | nil => simp [SetDistinct]
  | cons A rest ih =>
    obtain ⟨hA_dist, hrest_dist⟩ := List.pairwise_cons.mp hdist
    have ⟨hAnd, hxA⟩ := hmem A (List.mem_cons_self ..)
    simp only [SetDistinct, List.map_cons, List.pairwise_cons]
    refine ⟨?_, ih hrest_dist (fun B hB => hmem B (List.mem_cons_of_mem _ hB))⟩
    intro B' hB'
    rcases List.mem_map.mp hB' with ⟨B, hB, rfl⟩
    have ⟨hBnd, hxB⟩ := hmem B (List.mem_cons_of_mem _ hB)
    rcases hA_dist B hB with ⟨z, hz⟩
    have hzx : z ≠ x₀ := by
      intro heq; subst heq
      apply hz
      exact propext ⟨fun _ => hxB, fun _ => hxA⟩
    refine ⟨z, ?_⟩
    intro heq
    apply hz
    have h1 : (z ∈ A.erase x₀) ↔ (z ∈ A) := by
      rw [mem_erase_of_nodup hAnd x₀ z]; exact ⟨fun h => h.2, fun h => ⟨hzx, h⟩⟩
    have h2 : (z ∈ B.erase x₀) ↔ (z ∈ B) := by
      rw [mem_erase_of_nodup hBnd x₀ z]; exact ⟨fun h => h.2, fun h => ⟨hzx, h⟩⟩
    exact propext ⟨fun h => h2.mp (heq ▸ h1.mpr h), fun h => h1.mp (heq.symm ▸ h2.mpr h)⟩

/-- Helper: lifting a sunflower `S'` of erased sets back to a sunflower `S` in `F₀`. -/
private theorem lift_sunflower {α : Type} [DecidableEq α]
    (F₀ : List (List α)) (x₀ : α)
    (hmem : ∀ A ∈ F₀, A.Nodup ∧ x₀ ∈ A)
    (S' : List (List α)) (C' : List α)
    (hsub' : ∀ B ∈ S', B ∈ F₀.map (fun A => A.erase x₀))
    (hsun' : IsSunflower p S' C') :
    ∃ (S : List (List α)), (∀ A ∈ S, A ∈ F₀) ∧ IsSunflower p S (x₀ :: C') := by
  -- For each `B ∈ S'`, pick an original set `orig B ∈ F₀` with `orig B.erase x₀ = B`
  have hpick : ∀ B, B ∈ F₀.map (fun A => A.erase x₀) → ∃ A ∈ F₀, A.erase x₀ = B := by
    intro B hB; exact List.mem_map.mp hB
  -- Build `S` by recursion on `S'` keeping the exact correspondence
  have hbuild : ∀ (L : List (List α)), (∀ B ∈ L, B ∈ F₀.map (fun A => A.erase x₀)) →
      ∃ (S : List (List α)), S.length = L.length ∧ (∀ A ∈ S, A ∈ F₀) ∧
        S.map (fun A => A.erase x₀) = L := by
    intro L
    induction L with
    | nil => intro _; exact ⟨[], rfl, (fun _ h => by cases h), rfl⟩
    | cons B Bs ihL =>
      intro hL
      obtain ⟨A, hAF, hAe⟩ := hpick B (hL B (List.mem_cons_self ..))
      obtain ⟨Srest, hSlen, hSsub, hSmap⟩ := ihL (fun X hX => hL X (List.mem_cons_of_mem _ hX))
      refine ⟨A :: Srest, by simp [hSlen], ?_, by simp [hAe, hSmap]⟩
      intro X hX
      rcases List.mem_cons.mp hX with rfl | hm
      · exact hAF
      · exact hSsub X hm
  obtain ⟨S, hSlen, hSsub, hSmap⟩ := hbuild S' hsub'
  obtain ⟨hS'dist, hS'len, hS'int⟩ := hsun'
  refine ⟨S, hSsub, ?_, by omega, ?_⟩
  · -- `SetDistinct S`: since `S.map (·.erase x₀) = S'` is `SetDistinct`
    have hpull : ∀ (L : List (List α)), (∀ A ∈ L, A.Nodup ∧ x₀ ∈ A) →
        SetDistinct (L.map (fun A => A.erase x₀)) → SetDistinct L := by
      intro L
      induction L with
      | nil => intro _ _; simp [SetDistinct]
      | cons A As ihL =>
        intro hmL hd
        simp only [SetDistinct, List.map_cons, List.pairwise_cons] at hd ⊢
        obtain ⟨hA_all, hAs_dist⟩ := hd
        refine ⟨?_, ihL (fun X hX => hmL X (List.mem_cons_of_mem _ hX)) hAs_dist⟩
        intro B hB
        have ⟨hAnd, _⟩ := hmL A (List.mem_cons_self ..)
        have ⟨hBnd, _⟩ := hmL B (List.mem_cons_of_mem _ hB)
        rcases hA_all (B.erase x₀) (List.mem_map_of_mem hB) with ⟨z, hz⟩
        by_cases hzx : z = x₀
        · rw [hzx] at hz
          have h1 : x₀ ∉ A.erase x₀ := fun h => ((mem_erase_of_nodup hAnd x₀ x₀).mp h).1 rfl
          have h2 : x₀ ∉ B.erase x₀ := fun h => ((mem_erase_of_nodup hBnd x₀ x₀).mp h).1 rfl
          exact absurd (propext ⟨fun h => absurd h h1, fun h => absurd h h2⟩) hz
        · refine ⟨z, ?_⟩
          intro heq
          apply hz
          rw [mem_erase_of_nodup hAnd x₀ z, mem_erase_of_nodup hBnd x₀ z]
          exact propext ⟨fun ⟨h1, h2⟩ => ⟨h1, heq ▸ h2⟩, fun ⟨h1, h2⟩ => ⟨h1, heq.symm ▸ h2⟩⟩
    exact hpull S (fun A hA => hmem A (hSsub A hA)) (hSmap.symm ▸ hS'dist)
  · -- Pairwise intersection of distinct `A, B ∈ S` is `x₀ :: C'`
    intro A hA B hB hne x
    have ⟨hAnd, hxA⟩ := hmem A (hSsub A hA)
    have ⟨hBnd, hxB⟩ := hmem B (hSsub B hB)
    have hAe_mem : A.erase x₀ ∈ S' := hSmap ▸ List.mem_map_of_mem hA
    have hBe_mem : B.erase x₀ ∈ S' := hSmap ▸ List.mem_map_of_mem hB
    -- `A.erase x₀ ≠ B.erase x₀` because `S.map (·.erase x₀) = S'` is `Nodup` and `A ≠ B`
    have hAe_ne : A.erase x₀ ≠ B.erase x₀ := by
      have hmap_nd : (S.map (fun X => X.erase x₀)).Nodup := hSmap.symm ▸ setDistinct_nodup hS'dist
      have hinj : ∀ (L : List (List α)) (f : List α → List α), (L.map f).Nodup →
          ∀ X ∈ L, ∀ Y ∈ L, f X = f Y → X = Y := by
        intro L f
        induction L with
        | nil => intro _ _ h; cases h
        | cons U Us ihL =>
          intro hnd X hX Y hY hfeq
          simp only [List.map_cons, List.nodup_cons] at hnd
          rcases List.mem_cons.mp hX with rfl | hXm
          · rcases List.mem_cons.mp hY with rfl | hYm
            · rfl
            · exact absurd (hfeq ▸ List.mem_map_of_mem hYm) hnd.1
          · rcases List.mem_cons.mp hY with rfl | hYm
            · exact absurd (hfeq.symm ▸ List.mem_map_of_mem hXm) hnd.1
            · exact ihL hnd.2 X hXm Y hYm hfeq
      intro heq
      exact hne (hinj S (fun X => X.erase x₀) hmap_nd A hA B hB heq)
    by_cases hxx : x = x₀
    · subst hxx
      exact ⟨fun _ => List.mem_cons_self .., fun _ => ⟨hxA, hxB⟩⟩
    · have hint := hS'int (A.erase x₀) hAe_mem (B.erase x₀) hBe_mem hAe_ne x
      rw [mem_erase_of_nodup hAnd x₀ x, mem_erase_of_nodup hBnd x₀ x] at hint
      constructor
      · rintro ⟨hxAm, hxBm⟩
        exact List.mem_cons_of_mem _ (hint.mp ⟨⟨hxx, hxAm⟩, ⟨hxx, hxBm⟩⟩)
      · intro hxC
        rcases List.mem_cons.mp hxC with rfl | hxC'
        · exact absurd rfl hxx
        · have ⟨h1, h2⟩ := hint.mpr hxC'
          exact ⟨h1.2, h2.2⟩

/-! ## Section 2: The Erdős–Rado Sunflower Lemma (1960) -/

/-- **The Erdős–Rado Sunflower Lemma (`erdos_rado_sunflower`)**:
    For every `k : Nat`, `p ≥ 2`, and every extensionally distinct family `F` of
    duplicate-free sets of cardinality `≤ k` satisfying `fact k * (p - 1)^k < F.length`,
    `F` contains a `p`-petal sunflower! -/
theorem erdos_rado_sunflower {α : Type} [DecidableEq α] :
    ∀ (k p : Nat), 2 ≤ p →
      ∀ (F : List (List α)), SetDistinct F → (∀ A ∈ F, A.Nodup ∧ A.length ≤ k) →
      fact k * (p - 1) ^ k < F.length →
      ∃ (S : List (List α)) (C : List α), (∀ A ∈ S, A ∈ F) ∧ IsSunflower p S C := by
  intro k
  induction k with
  | zero =>
    intro p _ F hFdist hFsz hbig
    simp only [fact, Nat.pow_zero, Nat.mul_one] at hbig
    cases F with
    | nil => simp at hbig
    | cons A rest =>
      cases rest with
      | nil => simp at hbig
      | cons B _ =>
        have hA : A = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hFsz A (List.mem_cons_self ..)).2)
        have hB : B = [] := List.eq_nil_of_length_eq_zero
          (Nat.eq_zero_of_le_zero (hFsz B (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2)
        subst hA; subst hB
        obtain ⟨hnot, _⟩ := List.nodup_cons.mp (setDistinct_nodup hFdist)
        exact absurd (List.mem_cons_self ..) hnot
  | succ k ih =>
    intro p hp F hFdist hFsz hbig
    let Fne := F.filter (fun A => !A.isEmpty)
    let Dne := greedyDisjoint Fne
    by_cases hDne_big : p ≤ Dne.length
    · refine ⟨Dne.take p, [], ?_, ?_, ?_, ?_⟩
      · intro A hA
        exact (List.mem_filter.mp (greedyDisjoint_sub Fne A (List.mem_of_mem_take hA))).1
      · exact setDistinct_take p (greedyDisjoint_setDistinct Fne (setDistinct_filter _ hFdist))
      · rw [List.length_take]; omega
      · intro A hA B hB hne x
        have hdisj := greedyDisjoint_pairwise Fne A (List.mem_of_mem_take hA) B (List.mem_of_mem_take hB) hne
        constructor
        · rintro ⟨hxA, hxB⟩; exact absurd hxB (hdisj x hxA)
        · intro h; cases h
    · by_cases hnil : [] ∈ F ∧ Dne.length = p - 1
      · obtain ⟨hnilF, hDne_eq⟩ := hnil
        refine ⟨[] :: Dne, [], ?_, ?_, ?_, ?_⟩
        · intro A hA
          rcases List.mem_cons.mp hA with rfl | hm
          · exact hnilF
          · exact (List.mem_filter.mp (greedyDisjoint_sub Fne A hm)).1
        · simp only [SetDistinct, List.pairwise_cons]
          refine ⟨?_, greedyDisjoint_setDistinct Fne (setDistinct_filter _ hFdist)⟩
          intro B hB
          have hBne := (List.mem_filter.mp (greedyDisjoint_sub Fne B hB)).2
          cases B with
          | nil => simp at hBne
          | cons b bs =>
            refine ⟨b, ?_⟩
            intro heq
            have : b ∈ ([] : List α) := heq.symm ▸ List.mem_cons_self ..
            cases this
        · rw [List.length_cons, hDne_eq]; omega
        · intro A hA B hB hne x
          constructor
          · rintro ⟨hxA, hxB⟩
            rcases List.mem_cons.mp hA with rfl | hAm
            · cases hxA
            · rcases List.mem_cons.mp hB with rfl | hBm
              · cases hxB
              · exact absurd hxB (greedyDisjoint_pairwise Fne A hAm B hBm hne x hxA)
          · intro h; cases h
      · let U := Dne.flatten
        have hU_len : U.length ≤ Dne.length * (k + 1) := by
          have hgen : ∀ (ls : List (List α)), (∀ A ∈ ls, A.length ≤ k + 1) →
              ls.flatten.length ≤ ls.length * (k + 1) := by
            intro ls
            induction ls with
            | nil => intro _; simp
            | cons A As ihA =>
              intro hlen
              simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
              have h1 := hlen A (List.mem_cons_self ..)
              have h2 := ihA (fun B hB => hlen B (List.mem_cons_of_mem _ hB))
              omega
          exact hgen Dne (fun A hA => (hFsz A (List.mem_filter.mp (greedyDisjoint_sub Fne A hA)).1).2)
        have hFne_big : U.length * (fact k * (p - 1) ^ k) < Fne.length := by
          have hfact_eq : fact (k + 1) * (p - 1) ^ (k + 1) =
              ((p - 1) * (k + 1)) * (fact k * (p - 1) ^ k) := by
            simp only [fact, Nat.pow_succ]; ac_rfl
          rw [hfact_eq] at hbig
          by_cases hnilF : [] ∈ F
          · have hDne_ne : Dne.length ≠ p - 1 := fun h => hnil ⟨hnilF, h⟩
            have hDne_le2 : Dne.length + 1 ≤ p - 1 := by omega
            have hFne_ge : F.length ≤ Fne.length + 1 := by
              have hgen : ∀ (ls : List (List α)), ls.Nodup → ls.length ≤ (ls.filter (fun A => !A.isEmpty)).length + 1 := by
                intro ls; induction ls with
                | nil => intro _; simp
                | cons A As ihA =>
                  intro hnd'
                  obtain ⟨hnot, hnd''⟩ := List.nodup_cons.mp hnd'
                  rw [List.length_cons, List.filter_cons]
                  cases A with
                  | nil =>
                    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    have hall : As.filter (fun B => !B.isEmpty) = As := by
                      apply List.filter_eq_self.mpr
                      intro B hB
                      cases B with
                      | nil => exact absurd hB hnot
                      | cons _ _ => rfl
                    rw [hall]; omega
                  | cons _ _ =>
                    simp only [List.isEmpty_cons, Bool.not_false, ↓reduceIte, List.length_cons]
                    have := ihA hnd''; omega
              exact hgen F (setDistinct_nodup hFdist)
            have hpos_M : 1 ≤ fact k * (p - 1) ^ k := by
              have hfpos : ∀ m, 1 ≤ fact m := by
                intro m; induction m with
                | zero => decide
                | succ m ihm => simp only [fact]; exact Nat.mul_pos (Nat.succ_pos m) ihm
              have hpm : 0 < p - 1 := by omega
              exact Nat.mul_pos (hfpos k) (Nat.pow_pos hpm)
            have hU_small : U.length + (k + 1) ≤ (p - 1) * (k + 1) := by
              have := Nat.mul_le_mul_right (k + 1) hDne_le2
              rw [Nat.add_mul, Nat.one_mul] at this; omega
            have hmul : U.length * (fact k * (p - 1) ^ k) + (k + 1) * (fact k * (p - 1) ^ k) ≤
                ((p - 1) * (k + 1)) * (fact k * (p - 1) ^ k) := by
              rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hU_small
            have hk1 : 1 ≤ (k + 1) * (fact k * (p - 1) ^ k) := Nat.mul_pos (Nat.succ_pos k) hpos_M
            omega
          · have hFne_eq : Fne = F := by
              apply List.filter_eq_self.mpr
              intro A hA
              cases A with
              | nil => exact absurd hA hnilF
              | cons _ _ => rfl
            rw [hFne_eq]
            have hDne_le1 : Dne.length ≤ p - 1 := by omega
            have hU_le : U.length ≤ (p - 1) * (k + 1) :=
              Nat.le_trans hU_len (Nat.mul_le_mul_right (k + 1) hDne_le1)
            exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hU_le) hbig
        have hneFne : ∀ X ∈ Fne, X ≠ [] := by
          intro X hX; have hf := (List.mem_filter.mp hX).2
          cases X with | nil => simp at hf | cons _ _ => simp
        have hhit : ∀ A ∈ Fne, ∃ x ∈ U, x ∈ A := by
          intro A hA
          obtain ⟨B, hB, x, hxA, hxB⟩ := greedyDisjoint_maximal_nonempty Fne hneFne A hA
          exact ⟨x, List.mem_flatten.mpr ⟨B, hB, hxB⟩, hxA⟩
        obtain ⟨x0, _, hF0_big⟩ := pigeonhole_hitting_set Fne U (fact k * (p - 1) ^ k) hhit hFne_big
        let F0 := Fne.filter (fun A => A.elem x0)
        let F' := F0.map (fun A => A.erase x0)
        have hF0_mem : ∀ A ∈ F0, A.Nodup ∧ x0 ∈ A := by
          intro A hA
          obtain ⟨hAFne, hAx⟩ := List.mem_filter.mp hA
          have hAF := (List.mem_filter.mp hAFne).1
          exact ⟨(hFsz A hAF).1, List.mem_of_elem_eq_true hAx⟩
        have hF0_dist : SetDistinct F0 := setDistinct_filter _ (setDistinct_filter _ hFdist)
        have hF'_dist : SetDistinct F' := setDistinct_map_erase F0 x0 hF0_dist hF0_mem
        have hF'_sz : ∀ B ∈ F', B.Nodup ∧ B.length ≤ k := by
          intro B hB
          rcases List.mem_map.mp hB with ⟨A, hA, rfl⟩
          obtain ⟨hAFne, hAx⟩ := List.mem_filter.mp hA
          have hAF := (List.mem_filter.mp hAFne).1
          have ⟨hAnd, hAlen⟩ := hFsz A hAF
          have hx0A : x0 ∈ A := List.mem_of_elem_eq_true hAx
          refine ⟨List.Nodup.erase x0 hAnd, ?_⟩
          rw [List.length_erase_of_mem hx0A]
          omega
        have hF'_big : fact k * (p - 1) ^ k < F'.length := by
          rw [List.length_map]; exact hF0_big
        obtain ⟨S', C', hS'sub, hS'sun⟩ := ih p hp F' hF'_dist hF'_sz hF'_big
        obtain ⟨S, hSsub, hSsun⟩ := lift_sunflower F0 x0 hF0_mem S' C' hS'sub hS'sun
        refine ⟨S, x0 :: C', ?_, hSsun⟩
        intro A hA
        exact (List.mem_filter.mp (List.mem_filter.mp (hSsub A hA)).1).1

/-! ## Section 3: Razborov's Method of Approximations Error Accumulation -/

/-- **Razborov's Gate-by-Gate Approximation Error Bound**:
    If a circuit of `s` gates is approximated gate-by-gate, and at each gate `g < s`
    the set of inputs where the approximator newly disagrees with the exact gate output
    has size at most `E`, then the total number of inputs where the final approximator
    disagrees with the circuit is at most `s * E`! -/
theorem razborov_approximation_bound {X : Type} (inputs : List X) (s E : Nat)
    (exactGate approxGate : Nat → X → Bool)
    (hinit : ∀ x ∈ inputs, exactGate 0 x = approxGate 0 x)
    (hstep : ∀ g < s,
      (inputs.filter (fun x => exactGate (g + 1) x != approxGate (g + 1) x &&
        (exactGate g x == approxGate g x))).length ≤ E) :
    (inputs.filter (fun x => exactGate s x != approxGate s x)).length ≤ s * E := by
  induction s with
  | zero =>
    have h0 : inputs.filter (fun x => exactGate 0 x != approxGate 0 x) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx; simp [hinit x hx]
    rw [h0]; simp
  | succ s ih =>
    have hrec := ih (fun g hg => hstep g (Nat.lt_succ_of_lt hg))
    have hnew := hstep s (Nat.lt_succ_self s)
    have hunion : (inputs.filter (fun x => exactGate (s + 1) x != approxGate (s + 1) x)).length ≤
        (inputs.filter (fun x => exactGate s x != approxGate s x)).length +
        (inputs.filter (fun x => exactGate (s + 1) x != approxGate (s + 1) x &&
          (exactGate s x == approxGate s x))).length := by
      have hgen : ∀ (ls : List X),
          (ls.filter (fun x => exactGate (s + 1) x != approxGate (s + 1) x)).length ≤
          (ls.filter (fun x => exactGate s x != approxGate s x)).length +
          (ls.filter (fun x => exactGate (s + 1) x != approxGate (s + 1) x &&
            (exactGate s x == approxGate s x))).length := by
        intro ls; induction ls with
        | nil => simp
        | cons x xs ihx =>
          rw [List.filter_cons, List.filter_cons, List.filter_cons]
          cases exactGate (s + 1) x <;> cases approxGate (s + 1) x <;>
            cases exactGate s x <;> cases approxGate s x <;> simp <;> omega
      exact hgen inputs
    rw [Nat.add_mul, Nat.one_mul]
    omega

end ComplexityTheory.SunflowerMonotone

#print axioms ComplexityTheory.SunflowerMonotone.erdos_rado_sunflower
#print axioms ComplexityTheory.SunflowerMonotone.pigeonhole_hitting_set
#print axioms ComplexityTheory.SunflowerMonotone.razborov_approximation_bound
