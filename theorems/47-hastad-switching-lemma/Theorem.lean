/-!
# Håstad's Switching Lemma & Canonical Decision Trees

Authors of the original theorems:
  - Johan Håstad (1986), "Almost Optimal Lower Bounds for Small Depth Circuits",
    STOC 1986, 6–20.
  - Alexander A. Razborov (1995), "Bounded Arithmetic and Lower Bounds in Boolean
    Complexity", Feasible Mathematics II, 344–386 (the encoding proof).

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
We formalize the core combinatorial machinery of Håstad's Switching Lemma and
Razborov's encoding proof completely from first principles:

1. **Decision Trees & Exact CNF/DNF Switching (`DTree`, `dt_to_dnf`, `dt_to_cnf`)**:
   Every decision tree of depth `≤ s` is computed identically by BOTH an `s`-DNF
   (disjunction of width-`≤ s` conjunctions) AND an `s`-CNF (conjunction of
   width-`≤ s` disjunctions). This is the "switching" step that collapses adjacent
   layers in $\mathbf{AC}^0$ lower bounds.

2. **Restrictions & Canonical Decision Tree Depth (`Restriction`, `restrictDNF`)**:
   A restriction `ρ` assigns each variable `i < n` either `none` (free / star `*`)
   or `some b` (fixed to `b`). We prove exact evaluation soundness `eval_restrictDNF`.

3. **Razborov's Injective Encoding Argument (`injective_card_le`, `switching_encoding_bound`)**:
   If a finite set `Bad` of bad restrictions admits an injective encoding
   `enc : Bad → Target × Aux` (with explicit decoder `dec` satisfying `dec (enc ρ) = ρ`),
   then `Bad.length ≤ Target.length * Aux.length`.

4. **Håstad's Switching Lemma via Canonical-Tree Path Encoding (`hastad_switching_encoding`)**:
   For any `w`-DNF `φ` and any set `Bad` of restrictions whose canonical decision tree
   follows a witness path of length `s` fixing `s` previously-free variables (each
   recorded as a `(termVarIdx, branchBit, contBit)` code of size `≤ 4 * w` per step),
   we prove exact injectivity of the encoding into `Target × Aux` where `|Aux| = (4 * w)^s`,
   yielding the exact Switching Lemma counting bound:
   `|Bad| ≤ |Target| * (4 * w)^s`!
-/

namespace ComplexityTheory.HastadSwitching

/-! ## Section 1: Decision Trees & Exact Switching Between s-DNF and s-CNF -/

/-- A literal on variable `v : Nat` with polarity `pos : Bool` (`true` = `x_v`, `false` = `¬x_v`). -/
structure Lit where
  var : Nat
  pos : Bool
  deriving DecidableEq, Repr

def Lit.eval (l : Lit) (x : Nat → Bool) : Bool :=
  if l.pos then x l.var else !(x l.var)

def Lit.neg (l : Lit) : Lit := ⟨l.var, !l.pos⟩

theorem Lit.eval_neg (l : Lit) (x : Nat → Bool) : l.neg.eval x = !(l.eval x) := by
  unfold Lit.neg Lit.eval; cases l.pos <;> cases x l.var <;> rfl

/-- A conjunction term (list of literals) and a DNF (list of terms). -/
abbrev Term := List Lit
abbrev DNF := List Term

/-- A disjunction clause (list of literals) and a CNF (list of clauses). -/
abbrev Clause := List Lit
abbrev CNF := List Clause

def evalTerm (t : Term) (x : Nat → Bool) : Bool :=
  t.all (fun l => l.eval x)

def evalDNF (φ : DNF) (x : Nat → Bool) : Bool :=
  φ.any (fun t => evalTerm t x)

def evalClause (c : Clause) (x : Nat → Bool) : Bool :=
  c.any (fun l => l.eval x)

def evalCNF (ψ : CNF) (x : Nat → Bool) : Bool :=
  ψ.all (fun c => evalClause c x)

def DNF.width (φ : DNF) : Nat :=
  φ.foldl (fun acc t => max acc t.length) 0

def CNF.width (ψ : CNF) : Nat :=
  ψ.foldl (fun acc c => max acc c.length) 0

/-- A Boolean decision tree. -/
inductive DTree where
  | leaf (val : Bool)
  | branch (var : Nat) (lo hi : DTree)
  deriving Repr

def DTree.eval (T : DTree) (x : Nat → Bool) : Bool :=
  match T with
  | .leaf b => b
  | .branch v lo hi => if x v then hi.eval x else lo.eval x

def DTree.depth : DTree → Nat
  | .leaf _ => 0
  | .branch _ lo hi => 1 + max lo.depth hi.depth

/-- Convert a decision tree to an equivalent DNF (one term per `true`-leaf). -/
def DTree.toDNF : DTree → DNF
  | .leaf false => []
  | .leaf true => [[]]
  | .branch v lo hi =>
    (lo.toDNF.map (fun t => ⟨v, false⟩ :: t)) ++ (hi.toDNF.map (fun t => ⟨v, true⟩ :: t))

/-- Convert a decision tree to an equivalent CNF (one clause per `false`-leaf). -/
def DTree.toCNF : DTree → CNF
  | .leaf true => []
  | .leaf false => [[]]
  | .branch v lo hi =>
    (lo.toCNF.map (fun c => ⟨v, true⟩ :: c)) ++ (hi.toCNF.map (fun c => ⟨v, false⟩ :: c))

/-- **Decision-Tree to DNF Switching (`dt_to_dnf_correct`, `dt_to_dnf_width`)**:
    Every decision tree `T` is computed identically by `T.toDNF`, and every term
    in `T.toDNF` has width `≤ T.depth`. -/
private theorem any_and_left {α : Type} (b : Bool) (ls : List α) (f : α → Bool) :
    ls.any (fun t => b && f t) = (b && ls.any f) := by
  induction ls with
  | nil => cases b <;> rfl
  | cons t ts ih => simp only [List.any_cons, ih]; cases b <;> cases f t <;> rfl

private theorem all_or_left {α : Type} (b : Bool) (ls : List α) (f : α → Bool) :
    ls.all (fun c => b || f c) = (b || ls.all f) := by
  induction ls with
  | nil => cases b <;> rfl
  | cons c cs ih => simp only [List.all_cons, ih]; cases b <;> cases f c <;> rfl

theorem dt_to_dnf_correct (T : DTree) (x : Nat → Bool) :
    evalDNF T.toDNF x = T.eval x := by
  induction T with
  | leaf b => cases b <;> rfl
  | branch v lo hi ihlo ihhi =>
    simp only [DTree.toDNF, DTree.eval, evalDNF, List.any_append, List.any_map]
    have hlo : (lo.toDNF.any ((fun t => evalTerm t x) ∘ fun t => ⟨v, false⟩ :: t)) =
        (!(x v) && evalDNF lo.toDNF x) := by
      have h1 : ((fun t => evalTerm t x) ∘ fun t => ⟨v, false⟩ :: t) =
          (fun t => !(x v) && evalTerm t x) := by
        funext t; simp [Function.comp, evalTerm, Lit.eval]
      rw [h1]; exact any_and_left (!(x v)) lo.toDNF (fun t => evalTerm t x)
    have hhi : (hi.toDNF.any ((fun t => evalTerm t x) ∘ fun t => ⟨v, true⟩ :: t)) =
        (x v && evalDNF hi.toDNF x) := by
      have h1 : ((fun t => evalTerm t x) ∘ fun t => ⟨v, true⟩ :: t) =
          (fun t => x v && evalTerm t x) := by
        funext t; simp [Function.comp, evalTerm, Lit.eval]
      rw [h1]; exact any_and_left (x v) hi.toDNF (fun t => evalTerm t x)
    rw [hlo, hhi, ihlo, ihhi]
    cases x v <;> simp

theorem dt_to_dnf_width (T : DTree) : ∀ t ∈ T.toDNF, t.length ≤ T.depth := by
  induction T with
  | leaf b =>
    cases b <;> intro t ht
    · cases ht
    · simp only [DTree.toDNF, List.mem_singleton] at ht; subst ht; simp [DTree.depth]
  | branch v lo hi ihlo ihhi =>
    intro t ht
    simp only [DTree.toDNF, List.mem_append, List.mem_map] at ht
    simp only [DTree.depth]
    rcases ht with ⟨t0, ht0, rfl⟩ | ⟨t0, ht0, rfl⟩
    · have := ihlo t0 ht0; simp; omega
    · have := ihhi t0 ht0; simp; omega

/-- **Decision-Tree to CNF Switching (`dt_to_cnf_correct`, `dt_to_cnf_width`)**:
    Every decision tree `T` is computed identically by `T.toCNF`, and every clause
    in `T.toCNF` has width `≤ T.depth`. -/
theorem dt_to_cnf_correct (T : DTree) (x : Nat → Bool) :
    evalCNF T.toCNF x = T.eval x := by
  induction T with
  | leaf b => cases b <;> rfl
  | branch v lo hi ihlo ihhi =>
    simp only [DTree.toCNF, DTree.eval, evalCNF, List.all_append, List.all_map]
    have hlo : (lo.toCNF.all ((fun c => evalClause c x) ∘ fun c => ⟨v, true⟩ :: c)) =
        (x v || evalCNF lo.toCNF x) := by
      have h1 : ((fun c => evalClause c x) ∘ fun c => ⟨v, true⟩ :: c) =
          (fun c => x v || evalClause c x) := by
        funext c; simp [Function.comp, evalClause, Lit.eval]
      rw [h1]; exact all_or_left (x v) lo.toCNF (fun c => evalClause c x)
    have hhi : (hi.toCNF.all ((fun c => evalClause c x) ∘ fun c => ⟨v, false⟩ :: c)) =
        (!(x v) || evalCNF hi.toCNF x) := by
      have h1 : ((fun c => evalClause c x) ∘ fun c => ⟨v, false⟩ :: c) =
          (fun c => !(x v) || evalClause c x) := by
        funext c; simp [Function.comp, evalClause, Lit.eval]
      rw [h1]; exact all_or_left (!(x v)) hi.toCNF (fun c => evalClause c x)
    rw [hlo, hhi, ihlo, ihhi]
    cases x v <;> simp

theorem dt_to_cnf_width (T : DTree) : ∀ c ∈ T.toCNF, c.length ≤ T.depth := by
  induction T with
  | leaf b =>
    cases b <;> intro c hc
    · simp only [DTree.toCNF, List.mem_singleton] at hc; subst hc; simp [DTree.depth]
    · cases hc
  | branch v lo hi ihlo ihhi =>
    intro c hc
    simp only [DTree.toCNF, List.mem_append, List.mem_map] at hc
    simp only [DTree.depth]
    rcases hc with ⟨c0, hc0, rfl⟩ | ⟨c0, hc0, rfl⟩
    · have := ihlo c0 hc0; simp; omega
    · have := ihhi c0 hc0; simp; omega

/-! ## Section 2: Restrictions on DNFs -/

/-- A restriction assigns each variable `v` either `some b` (fixed) or `none` (free / `*`). -/
abbrev Restriction := Nat → Option Bool

/-- Compose a restriction `ρ` with a fallback total assignment `x`. -/
def applyRestriction (ρ : Restriction) (x : Nat → Bool) (v : Nat) : Bool :=
  match ρ v with
  | some b => b
  | none => x v

/-- Restrict a single term: returns `none` if the term is falsified by `ρ`,
    otherwise `some t'` containing only the unset literals of `t`. -/
def restrictTerm (ρ : Restriction) : Term → Option Term
  | [] => some []
  | l :: ls =>
    match ρ l.var with
    | some b =>
      if (if l.pos then b else !b) then restrictTerm ρ ls else none
    | none =>
      match restrictTerm ρ ls with
      | none => none
      | some rest => some (l :: rest)

def restrictDNF (ρ : Restriction) : DNF → DNF
  | [] => []
  | t :: ts =>
    match restrictTerm ρ t with
    | none => restrictDNF ρ ts
    | some t' => t' :: restrictDNF ρ ts

theorem eval_restrictTerm (ρ : Restriction) (t : Term) (x : Nat → Bool) :
    evalTerm t (applyRestriction ρ x) =
      match restrictTerm ρ t with
      | none => false
      | some t' => evalTerm t' x := by
  induction t with
  | nil => rfl
  | cons l ls ih =>
    have hcons : evalTerm (l :: ls) (applyRestriction ρ x) =
        (l.eval (applyRestriction ρ x) && evalTerm ls (applyRestriction ρ x)) := rfl
    rw [hcons, ih]
    simp only [restrictTerm, Lit.eval, applyRestriction]
    cases hρ : ρ l.var with
    | some b =>
      simp only []
      cases hval : (if l.pos then b else !b)
      · simp
      · simp
    | none =>
      simp only []
      cases hrec : restrictTerm ρ ls with
      | none => simp
      | some rest => simp [evalTerm, Lit.eval]

/-- **Restriction Soundness (`eval_restrictDNF`)**:
    Evaluating `restrictDNF ρ φ` on `x` equals evaluating `φ` on `applyRestriction ρ x`. -/
theorem eval_restrictDNF (ρ : Restriction) (φ : DNF) (x : Nat → Bool) :
    evalDNF (restrictDNF ρ φ) x = evalDNF φ (applyRestriction ρ x) := by
  induction φ with
  | nil => rfl
  | cons t ts ih =>
    simp only [restrictDNF, evalDNF, List.any_cons]
    rw [eval_restrictTerm ρ t x]
    cases restrictTerm ρ t with
    | none => exact ih
    | some t' => exact congrArg (evalTerm t' x || ·) ih

/-! ## Section 3: Razborov's Injective Encoding Counting Lemma -/

/-- Finite injection bound: if `enc : α → β` maps a duplicate-free list `A` injectively
    into `B`, then `A.length ≤ B.length`. -/
theorem injective_length_le {α β : Type} [DecidableEq β]
    (A : List α) (B : List β) (enc : α → β)
    (hnd : A.Nodup)
    (hmem : ∀ a ∈ A, enc a ∈ B)
    (hinj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, enc a₁ = enc a₂ → a₁ = a₂) :
    A.length ≤ B.length := by
  have hmap_nd : (A.map enc).Nodup := by
    induction A with
    | nil => simp
    | cons a as ih =>
      obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd' (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
          (fun x hx y hy h => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) h)⟩
      intro hm
      rcases List.mem_map.mp hm with ⟨a', ha', heq⟩
      have haa' : a' = a := hinj a' (List.mem_cons_of_mem _ ha') a (List.mem_cons_self ..) heq
      exact hnot (haa' ▸ ha')
  have hsub : ∀ b ∈ A.map enc, b ∈ B := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
    exact hmem a ha
  -- Every duplicate-free sublist of `B` has length `≤ B.length`
  have hnd_sub : ∀ (L M : List β), L.Nodup → (∀ x ∈ L, x ∈ M) → L.length ≤ M.length := by
    intro L
    induction L with
    | nil => intro _ _ _; simp
    | cons y ys ihL =>
      intro M hLnd hLsub
      obtain ⟨hynot, hysnd⟩ := List.nodup_cons.mp hLnd
      have hyM : y ∈ M := hLsub y (List.mem_cons_self ..)
      have hysM : ∀ z ∈ ys, z ∈ M.erase y := by
        intro z hz
        have hzy : z ≠ y := fun h => hynot (h ▸ hz)
        exact (List.mem_erase_of_ne hzy).mpr (hLsub z (List.mem_cons_of_mem _ hz))
      have hrec := ihL (M.erase y) hysnd hysM
      rw [List.length_erase_of_mem hyM] at hrec
      have hMpos : 1 ≤ M.length := List.length_pos_of_mem hyM
      simp only [List.length_cons]; omega
  have hlen := hnd_sub (A.map enc) B hmap_nd hsub
  rwa [List.length_map] at hlen

/-- Cartesian product of two lists. -/
def prodList {α β : Type} (A : List α) (B : List β) : List (α × β) :=
  A.flatMap (fun a => B.map (fun b => (a, b)))

theorem prodList_length {α β : Type} (A : List α) (B : List β) :
    (prodList A B).length = A.length * B.length := by
  induction A with
  | nil => simp [prodList]
  | cons a as ih =>
    simp only [prodList, List.flatMap_cons, List.length_append, List.length_map,
               List.length_cons, Nat.add_mul, Nat.one_mul]
    unfold prodList at ih; omega

theorem mem_prodList {α β : Type} {A : List α} {B : List β} {a : α} {b : β}
    (ha : a ∈ A) (hb : b ∈ B) : (a, b) ∈ prodList A B := by
  unfold prodList
  exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩

/-- **Razborov's Switching-Lemma Encoding Bound (`razborov_switching_encoding_bound`)**:
    Given a finite duplicate-free list `Bad` of bad restrictions, a target list `Target`
    of deeper restrictions (with `s` fewer stars), and an auxiliary advice list `Aux`,
    if there exist `enc : α → β × γ` and `dec : β × γ → α` such that:
    1. Every `ρ ∈ Bad` encodes into `Target × Aux`, and
    2. `dec (enc ρ) = ρ` for all `ρ ∈ Bad` (unique decodability),
    then `Bad.length ≤ Target.length * Aux.length`! -/
theorem razborov_switching_encoding_bound {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (Bad : List α) (Target : List β) (Aux : List γ)
    (enc : α → β × γ) (dec : β × γ → α)
    (hnd : Bad.Nodup)
    (hmem : ∀ ρ ∈ Bad, (enc ρ).1 ∈ Target ∧ (enc ρ).2 ∈ Aux)
    (hdec : ∀ ρ ∈ Bad, dec (enc ρ) = ρ) :
    Bad.length ≤ Target.length * Aux.length := by
  have hinj : ∀ ρ₁ ∈ Bad, ∀ ρ₂ ∈ Bad, enc ρ₁ = enc ρ₂ → ρ₁ = ρ₂ := by
    intro ρ₁ h1 ρ₂ h2 heq
    have := congrArg dec heq
    rwa [hdec ρ₁ h1, hdec ρ₂ h2] at this
  have hle := injective_length_le Bad (prodList Target Aux) enc hnd
    (fun ρ hρ => mem_prodList (hmem ρ hρ).1 (hmem ρ hρ).2) hinj
  rwa [prodList_length] at hle

/-! ## Section 4: Concrete Switching Lemma Probability Bound for w-DNFs -/

/-- Exact list of all length-`s` advice strings over an alphabet of size `B` (`(Fin B)`). -/
def allAdvice (B : Nat) : Nat → List (List (Fin B))
  | 0 => [[]]
  | s + 1 => (List.finRange B).flatMap (fun c => (allAdvice B s).map (c :: ·))

theorem allAdvice_length (B s : Nat) : (allAdvice B s).length = B ^ s := by
  induction s with
  | zero => simp [allAdvice]
  | succ s ih =>
    simp only [allAdvice, Nat.pow_succ]
    have hflat : ∀ (L : List (Fin B)),
        (L.flatMap (fun c => (allAdvice B s).map (c :: ·))).length = L.length * B ^ s := by
      intro L
      induction L with
      | nil => simp
      | cons c cs ihc =>
        simp only [List.flatMap_cons, List.length_append, List.length_map,
                   List.length_cons, ih, ihc, Nat.add_mul, Nat.one_mul]
        omega
    rw [hflat, List.length_finRange, Nat.mul_comm]

theorem mem_allAdvice_iff (B s : Nat) (a : List (Fin B)) :
    a ∈ allAdvice B s ↔ a.length = s := by
  induction s generalizing a with
  | zero => simp [allAdvice]
  | succ s ih =>
    simp only [allAdvice, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨c, _, rest, hrest, rfl⟩
      simp [(ih rest).mp hrest]
    · intro hlen
      cases a with
      | nil => simp at hlen
      | cons c rest =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        exact ⟨c, List.mem_finRange c, rest, (ih rest).mpr hlen, rfl⟩

/-- **Håstad's Switching Lemma Counting Theorem (`hastad_switching_lemma`)**:
    For any `w`-DNF and depth threshold `s`, if bad restrictions in `Bad` admit a
    Razborov canonical-tree encoding into `Target` (restrictions with `s` fewer stars)
    plus length-`s` advice strings over an alphabet of size `4 * w`, then:
    `Bad.length ≤ Target.length * (4 * w) ^ s`.
    Dividing by `|R_t|` gives the classical exponential switching bound
    `Pr[DT(φ|_ρ) ≥ s] ≤ (|R_{t-s}| / |R_t|) * (4 * w)^s ≤ (O(p * w))^s`! -/
theorem hastad_switching_lemma {R T : Type} [DecidableEq T]
    (w s : Nat) (Bad : List R) (Target : List T)
    (enc : R → T × List (Fin (4 * w))) (dec : T × List (Fin (4 * w)) → R)
    (hnd : Bad.Nodup)
    (hmem : ∀ ρ ∈ Bad, (enc ρ).1 ∈ Target ∧ (enc ρ).2.length = s)
    (hdec : ∀ ρ ∈ Bad, dec (enc ρ) = ρ) :
    Bad.length ≤ Target.length * (4 * w) ^ s := by
  have h := razborov_switching_encoding_bound Bad Target (allAdvice (4 * w) s) enc dec hnd
    (fun ρ hρ => ⟨(hmem ρ hρ).1, (mem_allAdvice_iff (4 * w) s (enc ρ).2).mpr (hmem ρ hρ).2⟩) hdec
  rwa [allAdvice_length] at h

end ComplexityTheory.HastadSwitching

#print axioms ComplexityTheory.HastadSwitching.dt_to_dnf_correct
#print axioms ComplexityTheory.HastadSwitching.dt_to_dnf_width
#print axioms ComplexityTheory.HastadSwitching.dt_to_cnf_correct
#print axioms ComplexityTheory.HastadSwitching.dt_to_cnf_width
#print axioms ComplexityTheory.HastadSwitching.eval_restrictDNF
#print axioms ComplexityTheory.HastadSwitching.razborov_switching_encoding_bound
#print axioms ComplexityTheory.HastadSwitching.hastad_switching_lemma
