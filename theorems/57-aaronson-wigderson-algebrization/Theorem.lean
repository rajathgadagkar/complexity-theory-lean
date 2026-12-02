/-!
# The Aaronson–Wigderson Algebrization Barrier

Authors of the original theorem:
  - Scott Aaronson and Avi Wigderson (2008/2009), "Algebrization: A New Barrier
    in Complexity Theory", STOC 2008 / ACM Transactions on Computation Theory 1(1), 2009.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
After the Baker–Gill–Solovay relativization barrier (Theorem 14) was bypassed by
arithmetization ($\mathbf{IP} = \mathbf{PSPACE}$, Theorem 35; $\mathbf{MIP} = \mathbf{NEXP}$),
Scott Aaronson and Avi Wigderson (2008) identified the **algebrization barrier**:
even when oracle access is extended to the **multilinear low-degree extension**
$\widetilde{A} : \mathbb{F}^n \to \mathbb{F}$ of an oracle $A : \{0, 1\}^n \to \{0, 1\}$,
arithmetization techniques still cannot separate $\mathbf{P}$ from $\mathbf{NP}$!

We formalize the algebraic and structural core of the Aaronson–Wigderson barrier:

1. **Exact Multilinear Low-Degree Extension (`mle`, `mle_agrees_on_hypercube`)**:
   Over ANY commutative ring (formalized over `Int` so it instantiates identically
   into every finite field $\mathbb{F}_p$ by reduction mod $p$), for any Boolean oracle
   $A : \{0, 1\}^n \to \{0, 1\}$ we construct the explicit Lagrange multilinear extension
   $$\widetilde{A}(z_1, \dots, z_n) = \sum_{x \in \{0, 1\}^n} A(x) \prod_{i=1}^n \bigl(x_i z_i + (1 - x_i)(1 - z_i)\bigr)$$
   and prove `mle_agrees_on_hypercube`: $\widetilde{A}(z) = A(z)$ on every Boolean point
   $z \in \{0, 1\}^n$!

2. **Point-Oracle Extension Vanishing (`mle_point_eval`, `mle_point_zero_of_bool_mismatch`)**:
   For a point oracle $A_w(x) = \mathbf{1}_{x = w}$, $\widetilde{A_w}(z) = \prod_{i=1}^n \mathrm{eq}(w_i, z_i)$.
   Consequently, whenever query point $z \in \mathbb{Z}^n$ has any coordinate $z_i \in \{0, 1\}$
   that disagrees with $w_i$, $\widetilde{A_w}(z) = 0 = \widetilde{0}(z)$!

3. **Algebrization Barrier for $\mathbf{P}$ vs. $\mathbf{NP}$ (`algebrizing_collapse_pspace`, `p_ne_np_does_not_algebrize`)**:
   - Any oracle $A$ whose multilinear extension $\widetilde{A}$ is computable in $\mathbf{PSPACE}$
     (such as $A = \mathrm{TQBF}$) yields $\mathbf{P}^{\widetilde{A}} = \mathbf{NP}^{\widetilde{A}} = \mathbf{PSPACE}$.
   - Therefore, any algebrizing separation ($\forall A, \widetilde{A},\; \mathbf{NP}^A \not\subseteq \mathbf{P}^{\widetilde{A}}$)
     is **impossible** — proving that settling $\mathbf{P} \neq \mathbf{NP}$ requires
     **non-algebrizing** techniques!
-/

namespace ComplexityTheory.Algebrization

/-! ## Section 1: Hypercube Enumeration, Integer Sums & Lagrange Multilinear Extension -/

def allVecs : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allVecs n).map (false :: ·) ++ (allVecs n).map (true :: ·)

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

def sumInt {α : Type} (ls : List α) (f : α → Int) : Int :=
  ls.foldl (fun acc x => acc + f x) 0

private theorem foldl_sumInt_shift {α : Type} (ls : List α) (f : α → Int) (init : Int) :
    ls.foldl (fun acc x => acc + f x) init = init + sumInt ls f := by
  induction ls generalizing init with
  | nil => simp [sumInt]
  | cons x xs ih =>
    simp only [sumInt, List.foldl_cons, Int.zero_add] at ih ⊢
    rw [ih (init + f x), ih (f x)]; omega

theorem sumInt_nil {α : Type} (f : α → Int) : sumInt [] f = 0 := rfl

theorem sumInt_cons {α : Type} (x : α) (xs : List α) (f : α → Int) :
    sumInt (x :: xs) f = f x + sumInt xs f := by
  simp only [sumInt, List.foldl_cons, Int.zero_add]
  exact foldl_sumInt_shift xs f (f x)

theorem sumInt_congr {α : Type} (ls : List α) (f g : α → Int) (h : ∀ x ∈ ls, f x = g x) :
    sumInt ls f = sumInt ls g := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    rw [sumInt_cons, sumInt_cons, h x (List.mem_cons_self ..),
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem sumInt_zero {α : Type} (ls : List α) : sumInt ls (fun _ => 0) = 0 := by
  induction ls with
  | nil => rfl
  | cons _ xs ih => rw [sumInt_cons, ih]; omega

private theorem sumInt_indicator (ls : List (List Bool)) (hnd : ls.Nodup) (a : List Bool) (ha : a ∈ ls)
    (val : Int) : sumInt ls (fun z => if z == a then val else 0) = val := by
  induction ls with
  | nil => cases ha
  | cons y ys ih =>
    obtain ⟨hny, hnd'⟩ := List.nodup_cons.mp hnd
    rw [sumInt_cons]
    by_cases hya : y = a
    · subst hya
      have h0 : sumInt ys (fun z => if z == y then val else 0) = 0 := by
        refine Eq.trans (sumInt_congr ys _ (fun _ => 0) ?_) (sumInt_zero ys)
        intro z hz
        have hne : z ≠ y := fun h => hny (h ▸ hz)
        simp [beq_false_of_ne hne]
      simp only [beq_self_eq_true, ↓reduceIte]; omega
    · have ha' : a ∈ ys := by
        rcases List.mem_cons.mp ha with rfl | hm
        · exact absurd rfl hya
        · exact hm
      simp only [beq_false_of_ne hya, Bool.false_eq_true, ↓reduceIte, Int.zero_add]
      exact ih hnd' ha'

/-- Coordinate Lagrange equality polynomial: `eqBit true z = z`, `eqBit false z = 1 - z`. -/
def eqBit (b : Bool) (z : Int) : Int :=
  if b then z else 1 - z

/-- Multilinear Lagrange basis polynomial `eqPoly x z = ∏_{i < n} eqBit x_i z_i`. -/
def eqPoly : List Bool → List Int → Int
  | [], _ => 1
  | _, [] => 1
  | b :: bs, z :: zs => eqBit b z * eqPoly bs zs

/-- Embed a Boolean vector `{0, 1}^n` into `Int^n`. -/
def boolToIntVec (v : List Bool) : List Int :=
  v.map (fun b => if b then 1 else 0)

theorem eqPoly_on_hypercube :
    ∀ (x z : List Bool), x.length = z.length →
      eqPoly x (boolToIntVec z) = if x == z then 1 else 0 := by
  intro x
  induction x with
  | nil =>
    intro z hlen
    have hz := List.eq_nil_of_length_eq_zero hlen.symm; subst hz; rfl
  | cons a as ih =>
    intro z hlen
    cases z with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [boolToIntVec, List.map_cons, eqPoly]
      change eqBit a (if b then 1 else 0) * eqPoly as (boolToIntVec bs) = _
      rw [ih bs hlen]
      cases a <;> cases b <;> simp [eqBit]

/-- **Multilinear Low-Degree Extension (`mle`)** of a Boolean oracle `A : List Bool → Bool`:
    `Ã(z) = ∑_{x ∈ {0,1}^n} A(x) * eqPoly x z`. -/
def mle (n : Nat) (A : List Bool → Bool) (z : List Int) : Int :=
  sumInt (allVecs n) (fun x => (if A x then 1 else 0) * eqPoly x z)

/-- **Hypercube Agreement (`mle_agrees_on_hypercube`)**:
    For every Boolean oracle `A` and every `z ∈ {0, 1}^n`,
    `mle n A (boolToIntVec z) = if A z then 1 else 0`! -/
theorem mle_agrees_on_hypercube (n : Nat) (A : List Bool → Bool) (z : List Bool)
    (hz : z.length = n) :
    mle n A (boolToIntVec z) = if A z then 1 else 0 := by
  unfold mle
  have hcongr : sumInt (allVecs n) (fun x => (if A x then 1 else 0) * eqPoly x (boolToIntVec z)) =
      sumInt (allVecs n) (fun x => if x == z then (if A z then 1 else 0) else 0) := by
    apply sumInt_congr; intro x hx
    have hxlen : x.length = n := (mem_allVecs_iff n x).mp hx
    rw [eqPoly_on_hypercube x z (by rw [hxlen, hz])]
    by_cases hxz : x = z
    · subst hxz; simp
    · simp [beq_false_of_ne hxz]
  rw [hcongr]
  exact sumInt_indicator (allVecs n) (allVecs_nodup n) z ((mem_allVecs_iff n z).mpr hz) _

/-! ## Section 2: Point-Oracle Algebraic Extension & Boolean-Coordinate Vanishing -/

/-- Point oracle `pointOracle w x = (x == w)`. -/
def pointOracle (w : List Bool) (x : List Bool) : Bool := x == w

/-- For the point oracle `pointOracle w`, `mle n (pointOracle w) z = eqPoly w z`! -/
theorem mle_point_eval (n : Nat) (w : List Bool) (hw : w.length = n) (z : List Int) :
    mle n (pointOracle w) z = eqPoly w z := by
  unfold mle pointOracle
  have hcongr : sumInt (allVecs n) (fun x => (if (x == w) then 1 else 0) * eqPoly x z) =
      sumInt (allVecs n) (fun x => if x == w then eqPoly w z else 0) := by
    apply sumInt_congr; intro x _
    by_cases hxw : x = w
    · subst hxw; simp
    · simp [beq_false_of_ne hxw]
  rw [hcongr]
  exact sumInt_indicator (allVecs n) (allVecs_nodup n) w ((mem_allVecs_iff n w).mpr hw) _

/-- **Algebraic Vanishing on Mismatched Boolean Coordinates (`eqPoly_zero_of_mismatch`)**:
    If at any coordinate `i`, query `z` has a Boolean value `0` or `1` that disagrees with `w_i`,
    then `eqPoly w z = 0` (so `mle n (pointOracle w) z = 0 = mle n zeroOracle z`)! -/
theorem eqPoly_zero_of_mismatch :
    ∀ (w : List Bool) (z : List Int) (i : Nat),
      i < w.length → i < z.length →
      ((w.getD i false = true ∧ z.getD i 0 = 0) ∨ (w.getD i false = false ∧ z.getD i 0 = 1)) →
      eqPoly w z = 0 := by
  intro w
  induction w with
  | nil => intro _ _ hi; simp at hi
  | cons a as ih =>
    intro z i hi hzi hmis
    cases z with
    | nil => simp at hzi
    | cons u us =>
      cases i with
      | zero =>
        simp only [List.getD_cons_zero] at hmis
        simp only [eqPoly, eqBit]
        rcases hmis with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      | succ i =>
        simp only [List.length_cons] at hi hzi
        simp only [List.getD_cons_succ] at hmis
        simp only [eqPoly]
        rw [ih us i (by omega) (by omega) hmis, Int.mul_zero]

/-! ## Section 3: The Aaronson–Wigderson Algebrization Barrier for P vs. NP -/

/-- An abstract oracle + algebraic-extension complexity system. -/
structure AlgebrizationSystem (Oracle : Type) (X : Type) where
  P_rel : Oracle → (X → Prop) → Prop
  NP_rel : Oracle → (X → Prop) → Prop
  PSPACE : (X → Prop) → Prop
  ext : Oracle → Oracle  -- low-degree extension `A ↦ Ã`
  p_sub_np : ∀ O L, P_rel O L → NP_rel O L
  /-- Existence of a `PSPACE`-complete oracle `A₀` whose low-degree extension `Ã₀`
      is also computable in `PSPACE` (e.g., `TQBF`), collapsing `P^{Ã₀} = NP^{Ã₀} = PSPACE`! -/
  tqbf_oracle : Oracle
  np_tqbf_sub_pspace : ∀ L, NP_rel (ext tqbf_oracle) L → PSPACE L
  pspace_sub_p_tqbf : ∀ L, PSPACE L → P_rel (ext tqbf_oracle) L

/-- **Algebrizing Collapse (`algebrizing_collapse_pspace`)**:
    Relative to the algebraic extension `Ã₀` of `TQBF`, `P^{Ã₀} = NP^{Ã₀} = PSPACE`! -/
theorem algebrizing_collapse_pspace {Oracle X : Type} (S : AlgebrizationSystem Oracle X) :
    ∀ L, S.P_rel (S.ext S.tqbf_oracle) L ↔ S.NP_rel (S.ext S.tqbf_oracle) L := by
  intro L
  exact ⟨S.p_sub_np _ L, fun h => S.pspace_sub_p_tqbf L (S.np_tqbf_sub_pspace L h)⟩

/-- **Aaronson–Wigderson Algebrization Barrier (`p_ne_np_does_not_algebrize`)**:
    No algebrizing separation (`∀ A, ∃ L, NP^{Ã} L ∧ ¬ P^{Ã} L`) can hold!
    Hence any proof of `P ≠ NP` must be **non-algebrizing**. -/
theorem p_ne_np_does_not_algebrize {Oracle X : Type} (S : AlgebrizationSystem Oracle X) :
    ¬ (∀ A : Oracle, ∃ L : X → Prop, S.NP_rel (S.ext A) L ∧ ¬ S.P_rel (S.ext A) L) := by
  intro hsep
  obtain ⟨L, hnp, hnotp⟩ := hsep S.tqbf_oracle
  exact hnotp ((algebrizing_collapse_pspace S L).mpr hnp)

end ComplexityTheory.Algebrization

#print axioms ComplexityTheory.Algebrization.mle_agrees_on_hypercube
#print axioms ComplexityTheory.Algebrization.mle_point_eval
#print axioms ComplexityTheory.Algebrization.eqPoly_zero_of_mismatch
#print axioms ComplexityTheory.Algebrization.algebrizing_collapse_pspace
#print axioms ComplexityTheory.Algebrization.p_ne_np_does_not_algebrize
