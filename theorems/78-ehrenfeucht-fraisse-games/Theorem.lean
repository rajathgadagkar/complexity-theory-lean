/-!
# Ehrenfeucht–Fraïssé Games & EVEN ∉ FO

Authors of the original theorem:
  - Roland Fraïssé (1954), "Sur quelques classifications des systèmes de relations",
    Publications Scientifiques de l'Université d'Alger, Série A, 1, 35–182.
  - Andrzej Ehrenfeucht (1961), "An application of games to the completeness problem
    for formalized theories", Fundamenta Mathematicae 49, 129–141.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
The **Ehrenfeucht–Fraïssé (EF) Theorem** is the fundamental tool of finite model theory
and descriptive complexity: two structures $\mathcal{A}$ and $\mathcal{B}$ agree on all
first-order sentences of quantifier rank $\le k$ **if and only if** Duplicator has a
winning strategy in the $k$-round back-and-forth game on $(\mathcal{A}, \mathcal{B})$.

We formalize the complete **Ehrenfeucht–Fraïssé Soundness Theorem** and its canonical
inexpressibility application from first principles:

1. **First-Order Logic with Quantifier Rank (`FOForm`, `qrank`, `eval`)**:
   Formulas over finite linear orders `(Fin n, <, =)` with `qrank : FOForm → Nat`.

2. **The $k$-Round EF Game (`PartialIso`, `EFEquiv`)**:
   - `PartialIso A B xs ys`: `xs` and `ys` have equal length and preserve `=` and `<`
     pairwise at every index.
   - `EFEquiv A B k xs ys`: Duplicator's $k$-round winning strategy from pebble tuple
     `(xs, ys)`.

3. **Ehrenfeucht–Fraïssé Theorem (`ef_implies_fo_equiv`)**:
   If `EFEquiv A B k xs ys`, then for every `FOForm` `φ` with `φ.qrank ≤ k`,
   `φ.eval A xs = φ.eval B ys`!

4. **Linear Order EF Strategy (`closeK_implies_efEquiv`)**:
   For any `m ≥ 2^k` and `n ≥ 2^k`, `EFEquiv m n k [] []`!

5. **Inexpressibility of Parity (`even_not_fo_definable`)**:
   No first-order sentence `φ` can define `EVEN` (`φ.eval n [] = true ↔ n % 2 = 0` for all `n`)!
-/

namespace ComplexityTheory.EhrenfeuchtFraisse

/-! ## Section 1: First-Order Logic on Finite Linear Orders -/

inductive FOForm where
  | eq (x y : Nat)
  | lt (x y : Nat)
  | neg (φ : FOForm)
  | conj (φ ψ : FOForm)
  | disj (φ ψ : FOForm)
  | ex (φ : FOForm)
  | all (φ : FOForm)
  deriving Repr

def FOForm.qrank : FOForm → Nat
  | .eq _ _ | .lt _ _ => 0
  | .neg φ => φ.qrank
  | .conj φ ψ | .disj φ ψ => max φ.qrank ψ.qrank
  | .ex φ | .all φ => φ.qrank + 1

def FOForm.eval (n : Nat) (env : List (Fin n)) : FOForm → Bool
  | .eq x y => match env[x]?, env[y]? with | some a, some b => a == b | _, _ => false
  | .lt x y => match env[x]?, env[y]? with | some a, some b => a.val < b.val | _, _ => false
  | .neg φ => !(φ.eval n env)
  | .conj φ ψ => φ.eval n env && ψ.eval n env
  | .disj φ ψ => φ.eval n env || ψ.eval n env
  | .ex φ => (List.finRange n).any (fun a => φ.eval n (a :: env))
  | .all φ => (List.finRange n).all (fun a => φ.eval n (a :: env))

/-! ## Section 2: Partial Isomorphisms & the EF Game -/

def PartialIso (A B : Nat) (xs : List (Fin A)) (ys : List (Fin B)) : Prop :=
  xs.length = ys.length ∧
  ∀ i j : Nat,
    match xs[i]?, xs[j]?, ys[i]?, ys[j]? with
    | some a₁, some a₂, some b₁, some b₂ =>
      (a₁.val = a₂.val ↔ b₁.val = b₂.val) ∧ (a₁.val < a₂.val ↔ b₁.val < b₂.val)
    | _, _, _, _ => True

def EFEquiv (A B : Nat) : Nat → List (Fin A) → List (Fin B) → Prop
  | 0, xs, ys => PartialIso A B xs ys
  | k + 1, xs, ys =>
    PartialIso A B xs ys ∧
    (∀ a : Fin A, ∃ b : Fin B, EFEquiv A B k (a :: xs) (b :: ys)) ∧
    (∀ b : Fin B, ∃ a : Fin A, EFEquiv A B k (a :: xs) (b :: ys))

theorem efEquiv_partialIso {A B k : Nat} {xs : List (Fin A)} {ys : List (Fin B)}
    (h : EFEquiv A B k xs ys) : PartialIso A B xs ys := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

/-- **Ehrenfeucht–Fraïssé Soundness Theorem (`ef_implies_fo_equiv`)**:
    If Duplicator has a $k$-round winning strategy from `(xs, ys)`, then
    every `FOForm` `φ` with `φ.qrank ≤ k` has the same truth value on `A` and `B`. -/
theorem ef_implies_fo_equiv {A B : Nat} (φ : FOForm) :
    ∀ {k : Nat} {xs : List (Fin A)} {ys : List (Fin B)},
      φ.qrank ≤ k → EFEquiv A B k xs ys → φ.eval A xs = φ.eval B ys := by
  induction φ with
  | eq x y =>
    intro k xs ys _ hEF
    have hp := efEquiv_partialIso hEF
    simp only [FOForm.eval]
    have hlen : xs.length = ys.length := hp.1
    cases hx : xs[x]? with
    | none =>
      have hy : ys[x]? = none := by
        rw [List.getElem?_eq_none_iff] at hx ⊢; omega
      simp [hy]
    | some a₁ =>
      have hxl : x < xs.length := (List.getElem?_eq_some_iff.mp hx).1
      have hyl : x < ys.length := by omega
      cases hy : ys[x]? with
      | none => rw [List.getElem?_eq_none_iff] at hy; omega
      | some b₁ =>
        cases hx2 : xs[y]? with
        | none =>
          have hy2 : ys[y]? = none := by
            rw [List.getElem?_eq_none_iff] at hx2 ⊢; omega
          simp [hy2]
        | some a₂ =>
          have hxl2 : y < xs.length := (List.getElem?_eq_some_iff.mp hx2).1
          have hyl2 : y < ys.length := by omega
          cases hy2 : ys[y]? with
          | none => rw [List.getElem?_eq_none_iff] at hy2; omega
          | some b₂ =>
            have hprop := hp.2 x y
            rw [hx, hx2, hy, hy2] at hprop
            rw [Bool.eq_iff_iff]
            simp only [beq_iff_eq, Fin.ext_iff]
            exact hprop.1
  | lt x y =>
    intro k xs ys _ hEF
    have hp := efEquiv_partialIso hEF
    simp only [FOForm.eval]
    have hlen : xs.length = ys.length := hp.1
    cases hx : xs[x]? with
    | none =>
      have hy : ys[x]? = none := by
        rw [List.getElem?_eq_none_iff] at hx ⊢; omega
      simp [hy]
    | some a₁ =>
      have hxl : x < xs.length := (List.getElem?_eq_some_iff.mp hx).1
      have hyl : x < ys.length := by omega
      cases hy : ys[x]? with
      | none => rw [List.getElem?_eq_none_iff] at hy; omega
      | some b₁ =>
        cases hx2 : xs[y]? with
        | none =>
          have hy2 : ys[y]? = none := by
            rw [List.getElem?_eq_none_iff] at hx2 ⊢; omega
          simp [hy2]
        | some a₂ =>
          have hxl2 : y < xs.length := (List.getElem?_eq_some_iff.mp hx2).1
          have hyl2 : y < ys.length := by omega
          cases hy2 : ys[y]? with
          | none => rw [List.getElem?_eq_none_iff] at hy2; omega
          | some b₂ =>
            have hprop := hp.2 x y
            rw [hx, hx2, hy, hy2] at hprop
            dsimp only
            rw [Bool.eq_iff_iff]
            simp only [decide_eq_true_eq]
            exact hprop.2
  | neg φ ih =>
    intro k xs ys hq hEF
    simp only [FOForm.eval, ih hq hEF]
  | conj φ ψ ihφ ihψ =>
    intro k xs ys hq hEF
    simp only [FOForm.qrank] at hq
    simp only [FOForm.eval, ihφ (by omega) hEF, ihψ (by omega) hEF]
  | disj φ ψ ihφ ihψ =>
    intro k xs ys hq hEF
    simp only [FOForm.qrank] at hq
    simp only [FOForm.eval, ihφ (by omega) hEF, ihψ (by omega) hEF]
  | ex φ ih =>
    intro k xs ys hq hEF
    cases k with
    | zero => simp [FOForm.qrank] at hq
    | succ k =>
      simp only [FOForm.qrank] at hq
      rw [Bool.eq_iff_iff]
      simp only [FOForm.eval, List.any_eq_true, List.mem_finRange, true_and]
      constructor
      · rintro ⟨a, ha⟩
        obtain ⟨b, hb⟩ := hEF.2.1 a
        refine ⟨b, ?_⟩
        rw [← ih (by omega) hb]; exact ha
      · rintro ⟨b, hb⟩
        obtain ⟨a, ha⟩ := hEF.2.2 b
        refine ⟨a, ?_⟩
        rw [ih (by omega) ha]; exact hb
  | all φ ih =>
    intro k xs ys hq hEF
    cases k with
    | zero => simp [FOForm.qrank] at hq
    | succ k =>
      simp only [FOForm.qrank] at hq
      rw [Bool.eq_iff_iff]
      simp only [FOForm.eval, List.all_eq_true, List.mem_finRange]
      constructor
      · intro hall b
        obtain ⟨a, ha⟩ := hEF.2.2 b
        rw [← ih (by omega) ha]; exact hall a
      · intro hall a
        obtain ⟨b, hb⟩ := hEF.2.1 a
        rw [ih (by omega) hb]; exact hall b

/-! ## Section 3: Linear Order EF Strategy & EVEN ∉ FO -/

def gapEq (d u v : Nat) : Prop :=
  (u < d ∨ v < d) → u = v

theorem gapEq_mono {d₁ d₂ u v : Nat} (hle : d₁ ≤ d₂) (h : gapEq d₂ u v) : gapEq d₁ u v := by
  intro hor; apply h; rcases hor with h1 | h2; exact Or.inl (by omega); exact Or.inr (by omega)

/-- Endpoint threshold `T k = 2 ^ k - 1`, satisfying `T 0 = 0` and `T (k + 1) = 2 * T k + 1`. -/
def T (k : Nat) : Nat := 2 ^ k - 1

theorem T_succ (k : Nat) : T (k + 1) = 2 * T k + 1 := by
  unfold T
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [Nat.pow_succ]; omega

theorem T_le_two_pow (k : Nat) : T k < 2 ^ k := by
  unfold T
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  omega

/-- Distance-preserving invariant `CloseK A B k xs ys` using threshold `T k = 2^k - 1`
    for endpoints and `2^k` for interior gaps (`a₂ - a₁`). -/
def CloseK (A B k : Nat) (xs : List (Fin A)) (ys : List (Fin B)) : Prop :=
  xs.length = ys.length ∧
  (∀ i : Nat, match xs[i]?, ys[i]? with
    | some a, some b =>
      gapEq (T k) a.val b.val ∧
      gapEq (T k) (A - 1 - a.val) (B - 1 - b.val)
    | _, _ => True) ∧
  (∀ i j : Nat, match xs[i]?, xs[j]?, ys[i]?, ys[j]? with
    | some a₁, some a₂, some b₁, some b₂ =>
      (a₁.val = a₂.val ↔ b₁.val = b₂.val) ∧
      (a₁.val < a₂.val ↔ b₁.val < b₂.val) ∧
      (a₁.val ≤ a₂.val → gapEq (2 ^ k) (a₂.val - a₁.val) (b₂.val - b₁.val))
    | _, _, _, _ => True)

theorem closeK_to_partialIso {A B k : Nat} {xs : List (Fin A)} {ys : List (Fin B)}
    (h : CloseK A B k xs ys) : PartialIso A B xs ys := by
  refine ⟨h.1, fun i j => ?_⟩
  have h1 := h.2.2 i j
  cases hxi : xs[i]? <;> cases hxj : xs[j]? <;> cases hyi : ys[i]? <;> cases hyj : ys[j]? <;> try trivial
  rw [hxi, hxj, hyi, hyj] at h1
  exact ⟨h1.1, h1.2.1⟩

theorem closeK_symm {A B k : Nat} {xs : List (Fin A)} {ys : List (Fin B)}
    (h : CloseK A B k xs ys) : CloseK B A k ys xs := by
  refine ⟨h.1.symm, fun i => ?_, fun i j => ?_⟩
  · have hi := h.2.1 i
    cases hxi : xs[i]? <;> cases hyi : ys[i]? <;> try trivial
    rw [hxi, hyi] at hi
    exact ⟨fun hor => (hi.1 hor.symm).symm, fun hor => (hi.2 hor.symm).symm⟩
  · have hij := h.2.2 i j
    cases hxi : xs[i]? <;> cases hxj : xs[j]? <;>
      cases hyi : ys[i]? <;> cases hyj : ys[j]? <;> try trivial
    rename_i a₁ a₂ b₁ b₂
    rw [hxi, hxj, hyi, hyj] at hij
    refine ⟨hij.1.symm, hij.2.1.symm, fun hle hor => ?_⟩
    have hle_a : a₁.val ≤ a₂.val := by
      by_cases hlt : b₁.val < b₂.val
      · exact Nat.le_of_lt (hij.2.1.mpr hlt)
      · have heq : b₁.val = b₂.val := by omega
        exact Nat.le_of_eq (hij.1.mpr heq)
    exact (hij.2.2 hle_a hor.symm).symm

/-- Nearest pebble strictly to the left of `a` in `xs[0..m-1]`. -/
def bestLeft {A B : Nat} (xs : List (Fin A)) (ys : List (Fin B)) (a : Fin A) :
    Nat → Option (Nat × Fin A × Fin B)
  | 0 => none
  | m + 1 =>
    let prev := bestLeft xs ys a m
    match xs[m]?, ys[m]? with
    | some ax, some by_ =>
      if ax.val < a.val then
        match prev with
        | none => some (m, ax, by_)
        | some (_, ax₀, _) => if ax₀.val ≤ ax.val then some (m, ax, by_) else prev
      else prev
    | _, _ => prev

theorem bestLeft_spec {A B : Nat} (xs : List (Fin A)) (ys : List (Fin B)) (a : Fin A)
    (hlen : xs.length = ys.length) : ∀ m ≤ xs.length,
    match bestLeft xs ys a m with
    | none => ∀ i < m, ∀ ax : Fin A, xs[i]? = some ax → a.val ≤ ax.val
    | some (idx, ax, by_) =>
      idx < m ∧ xs[idx]? = some ax ∧ ys[idx]? = some by_ ∧ ax.val < a.val ∧
      (∀ i < m, ∀ x : Fin A, xs[i]? = some x → x.val < a.val → x.val ≤ ax.val) := by
  intro m
  induction m with
  | zero => intro _ i hi; omega
  | succ m ih =>
    intro hm
    have ih' := ih (by omega)
    simp only [bestLeft]
    have hm_x : m < xs.length := by omega
    have hm_y : m < ys.length := by omega
    let ax_m := xs[m]'hm_x
    let by_m := ys[m]'hm_y
    have hxm : xs[m]? = some ax_m := List.getElem?_eq_some_iff.mpr ⟨hm_x, rfl⟩
    have hym : ys[m]? = some by_m := List.getElem?_eq_some_iff.mpr ⟨hm_y, rfl⟩
    rw [hxm, hym]
    by_cases hlt : ax_m.val < a.val
    · simp only [hlt, ↓reduceIte]
      cases hprev : bestLeft xs ys a m with
      | none =>
        rw [hprev] at ih'
        refine ⟨Nat.lt_succ_self m, hxm, hym, hlt, fun i hi x hx hxa => ?_⟩
        by_cases him : i = m
        · subst him; have he := Option.some.inj (hxm.symm.trans hx); subst he; exact Nat.le_refl _
        · exact absurd hxa (Nat.not_lt.mpr (ih' i (by omega) x hx))
      | some p =>
        rcases p with ⟨idx₀, ax₀, by₀⟩
        rw [hprev] at ih'
        by_cases hle : ax₀.val ≤ ax_m.val
        · simp only [hle, ↓reduceIte]
          refine ⟨Nat.lt_succ_self m, hxm, hym, hlt, fun i hi x hx hxa => ?_⟩
          by_cases him : i = m
          · subst him; have he := Option.some.inj (hxm.symm.trans hx); subst he; exact Nat.le_refl _
          · exact Nat.le_trans (ih'.2.2.2.2 i (by omega) x hx hxa) hle
        · simp only [hle, ↓reduceIte]
          refine ⟨Nat.lt_succ_of_lt ih'.1, ih'.2.1, ih'.2.2.1, ih'.2.2.2.1, fun i hi x hx hxa => ?_⟩
          by_cases him : i = m
          · subst him; have he := Option.some.inj (hxm.symm.trans hx); subst he; omega
          · exact ih'.2.2.2.2 i (by omega) x hx hxa
    · simp only [hlt, ↓reduceIte]
      cases hprev : bestLeft xs ys a m with
      | none =>
        rw [hprev] at ih'
        intro i hi x hx
        by_cases him : i = m
        · subst him; have he := Option.some.inj (hxm.symm.trans hx); subst he; omega
        · exact ih' i (by omega) x hx
      | some p =>
        rcases p with ⟨idx₀, ax₀, by₀⟩
        rw [hprev] at ih'
        refine ⟨Nat.lt_succ_of_lt ih'.1, ih'.2.1, ih'.2.2.1, ih'.2.2.2.1, fun i hi x hx hxa => ?_⟩
        by_cases him : i = m
        · subst him; have he := Option.some.inj (hxm.symm.trans hx); subst he; omega
        · exact ih'.2.2.2.2 i (by omega) x hx hxa

/-- Nearest pebble strictly to the right of `a` in `xs[0..m-1]`. -/
def bestRight {A B : Nat} (xs : List (Fin A)) (ys : List (Fin B)) (a : Fin A) :
    Nat → Option (Nat × Fin A × Fin B)
  | 0 => none
  | m + 1 =>
    let prev := bestRight xs ys a m
    match xs[m]?, ys[m]? with
    | some ax, some by_ =>
      if a.val < ax.val then
        match prev with
        | none => some (m, ax, by_)
        | some (_, ax₀, _) => if ax.val ≤ ax₀.val then some (m, ax, by_) else prev
      else prev
    | _, _ => prev

theorem bestRight_spec {A B : Nat} (xs : List (Fin A)) (ys : List (Fin B)) (a : Fin A)
    (hlen : xs.length = ys.length) : ∀ m ≤ xs.length,
    match bestRight xs ys a m with
    | none => ∀ i < m, ∀ ax : Fin A, xs[i]? = some ax → ax.val ≤ a.val
    | some (idx, ax, by_) =>
      idx < m ∧ xs[idx]? = some ax ∧ ys[idx]? = some by_ ∧ a.val < ax.val ∧
      (∀ i < m, ∀ x : Fin A, xs[i]? = some x → a.val < x.val → ax.val ≤ x.val) := by
  intro m
  induction m with
  | zero => intro _ i hi; omega
  | succ m ih =>
    intro hm
    have ih' := ih (by omega)
    simp only [bestRight]
    have hm_x : m < xs.length := by omega
    have hm_y : m < ys.length := by omega
    let ax_m := xs[m]'hm_x
    let by_m := ys[m]'hm_y
    have hxm : xs[m]? = some ax_m := List.getElem?_eq_some_iff.mpr ⟨hm_x, rfl⟩
    have hym : ys[m]? = some by_m := List.getElem?_eq_some_iff.mpr ⟨hm_y, rfl⟩
    rw [hxm, hym]
    by_cases hlt : a.val < ax_m.val
    · simp only [hlt, ↓reduceIte]
      cases hprev : bestRight xs ys a m with
      | none =>
        rw [hprev] at ih'
        refine ⟨Nat.lt_succ_self m, hxm, hym, hlt, fun i hi x hx hxa => ?_⟩
        by_cases him : i = m
        · subst him; have he := Option.some.inj (hxm.symm.trans hx); subst he; exact Nat.le_refl _
        · exact absurd hxa (Nat.not_lt.mpr (ih' i (by omega) x hx))
      | some p =>
        rcases p with ⟨idx₀, ax₀, by₀⟩
        rw [hprev] at ih'
        by_cases hle : ax_m.val ≤ ax₀.val
        · simp only [hle, ↓reduceIte]
          refine ⟨Nat.lt_succ_self m, hxm, hym, hlt, fun i hi x hx hxa => ?_⟩
          by_cases him : i = m
          · subst him; have he := Option.some.inj (hxm.symm.trans hx); subst he; exact Nat.le_refl _
          · exact Nat.le_trans hle (ih'.2.2.2.2 i (by omega) x hx hxa)
        · simp only [hle, ↓reduceIte]
          refine ⟨Nat.lt_succ_of_lt ih'.1, ih'.2.1, ih'.2.2.1, ih'.2.2.2.1, fun i hi x hx hxa => ?_⟩
          by_cases him : i = m
          · subst him; have he := Option.some.inj (hxm.symm.trans hx); subst he; omega
          · exact ih'.2.2.2.2 i (by omega) x hx hxa
    · simp only [hlt, ↓reduceIte]
      cases hprev : bestRight xs ys a m with
      | none =>
        rw [hprev] at ih'
        intro i hi x hx
        by_cases him : i = m
        · subst him; have he := Option.some.inj (hxm.symm.trans hx); subst he; omega
        · exact ih' i (by omega) x hx
      | some p =>
        rcases p with ⟨idx₀, ax₀, by₀⟩
        rw [hprev] at ih'
        refine ⟨Nat.lt_succ_of_lt ih'.1, ih'.2.1, ih'.2.2.1, ih'.2.2.2.1, fun i hi x hx hxa => ?_⟩
        by_cases him : i = m
        · subst him; have he := Option.some.inj (hxm.symm.trans hx); subst he; omega
        · exact ih'.2.2.2.2 i (by omega) x hx hxa

/-- **Linear-Order EF Step Lemma (`closeK_step`)**:
    Given `CloseK A B (k + 1) xs ys` with `2 ^ (k + 1) ≤ A, B`, any `a : Fin A`
    has a matching `b : Fin B` preserving `CloseK A B k (a :: xs) (b :: ys)`. -/
theorem closeK_step {A B k : Nat} (hA : 2 ^ (k + 1) ≤ A) (hB : 2 ^ (k + 1) ≤ B)
    {xs : List (Fin A)} {ys : List (Fin B)} (h : CloseK A B (k + 1) xs ys)
    (a : Fin A) : ∃ b : Fin B, CloseK A B k (a :: xs) (b :: ys) := by
  classical
  let d := 2 ^ k
  let tk := T k
  have hd2 : 2 ^ (k + 1) = 2 * d := by dsimp [d]; rw [Nat.pow_succ]; omega
  have htk1 : T (k + 1) = 2 * tk + 1 := T_succ k
  have htk_lt : tk < d := T_le_two_pow k
  have htk_d : tk + 1 = d := by dsimp [tk, d, T]; have := Nat.one_le_two_pow (n := k); omega
  have htk_eq : tk = T k := rfl
  have hB_d : 2 * d ≤ B := hd2 ▸ hB
  have hB_tk : 2 * tk + 2 ≤ B := by rw [← htk_d] at hB_d; omega
  -- Case 1: `a.val < tk`
  by_cases ha_left : a.val < tk
  · refine ⟨⟨a.val, by omega⟩, ?_⟩
    refine ⟨by simp [h.1], fun i => ?_, fun i j => ?_⟩
    · cases i with
      | zero =>
        simp only [List.getElem?_cons_zero]
        exact ⟨fun _ => rfl, fun hor => by rcases hor with h1 | h2 <;> omega⟩
      | succ i =>
        simp only [List.getElem?_cons_succ]
        have hi := h.2.1 i
        cases hxi : xs[i]? <;> cases hyi : ys[i]? <;> try trivial
        rw [hxi, hyi] at hi
        exact ⟨gapEq_mono (by omega) hi.1, gapEq_mono (by omega) hi.2⟩
    · have hpair : ∀ (x : Fin A) (y : Fin B),
          gapEq (T (k + 1)) x.val y.val →
          (a.val = x.val ↔ a.val = y.val) ∧
          (a.val < x.val ↔ a.val < y.val) ∧
          (a.val ≤ x.val → gapEq d (x.val - a.val) (y.val - a.val)) ∧
          (x.val = a.val ↔ y.val = a.val) ∧
          (x.val < a.val ↔ y.val < a.val) ∧
          (x.val ≤ a.val → gapEq d (a.val - x.val) (a.val - y.val)) := by
        intro x y hxy
        have h1 : x.val < 2 * tk + 1 ∨ y.val < 2 * tk + 1 → x.val = y.val := htk1 ▸ hxy
        refine ⟨⟨fun he => by have := h1 (Or.inl (by omega)); omega,
                 fun he => by have := h1 (Or.inr (by omega)); omega⟩,
                ⟨fun hlt => by
                   by_cases hx2 : x.val < 2 * tk + 1
                   · have := h1 (Or.inl hx2); omega
                   · by_cases hy2 : y.val < 2 * tk + 1
                     · have := h1 (Or.inr hy2); omega
                     · omega,
                 fun hlt => by
                   by_cases hx2 : x.val < 2 * tk + 1
                   · have := h1 (Or.inl hx2); omega
                   · by_cases hy2 : y.val < 2 * tk + 1
                     · have := h1 (Or.inr hy2); omega
                     · omega⟩,
                fun hle hor => by
                   by_cases hx2 : x.val < 2 * tk + 1
                   · have := h1 (Or.inl hx2); omega
                   · by_cases hy2 : y.val < 2 * tk + 1
                     · have := h1 (Or.inr hy2); omega
                     · omega,
                ⟨fun he => by have := h1 (Or.inl (by omega)); omega,
                 fun he => by have := h1 (Or.inr (by omega)); omega⟩,
                ⟨fun hlt => by have := h1 (Or.inl (by omega)); omega,
                 fun hlt => by have := h1 (Or.inr (by omega)); omega⟩,
                fun hle hor => by have := h1 (Or.inl (by omega)); omega⟩
      cases i with
      | zero =>
        cases j with
        | zero => simp [gapEq]
        | succ j =>
          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ]
          have hj := h.2.1 j
          cases hxj : xs[j]? <;> cases hyj : ys[j]? <;> try trivial
          rw [hxj, hyj] at hj
          have hp := hpair _ _ hj.1
          exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
      | succ i =>
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ]
          have hi := h.2.1 i
          cases hxi : xs[i]? <;> cases hyi : ys[i]? <;> try trivial
          rw [hxi, hyi] at hi
          have hp := hpair _ _ hi.1
          exact ⟨hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩
        | succ j =>
          simp only [List.getElem?_cons_succ]
          have hij := h.2.2 i j
          cases hxi : xs[i]? <;> cases hxj : xs[j]? <;> cases hyi : ys[i]? <;> cases hyj : ys[j]? <;> try trivial
          rw [hxi, hxj, hyi, hyj] at hij
          exact ⟨hij.1, hij.2.1, fun hle => gapEq_mono (by omega) (hij.2.2 hle)⟩
  -- Case 2: `A - 1 - a.val < tk`
  · by_cases ha_right : A - 1 - a.val < tk
    · refine ⟨⟨B - 1 - (A - 1 - a.val), by omega⟩, ?_⟩
      refine ⟨by simp [h.1], fun i => ?_, fun i j => ?_⟩
      · cases i with
        | zero =>
          simp only [List.getElem?_cons_zero]
          exact ⟨fun hor => by rcases hor with h1 | h2 <;> omega, fun _ => by omega⟩
        | succ i =>
          simp only [List.getElem?_cons_succ]
          have hi := h.2.1 i
          cases hxi : xs[i]? <;> cases hyi : ys[i]? <;> try trivial
          rw [hxi, hyi] at hi
          exact ⟨gapEq_mono (by omega) hi.1, gapEq_mono (by omega) hi.2⟩
      · have hpair : ∀ (x : Fin A) (y : Fin B),
            gapEq (T (k + 1)) (A - 1 - x.val) (B - 1 - y.val) →
            (a.val = x.val ↔ B - 1 - (A - 1 - a.val) = y.val) ∧
            (a.val < x.val ↔ B - 1 - (A - 1 - a.val) < y.val) ∧
            (a.val ≤ x.val → gapEq d (x.val - a.val) (y.val - (B - 1 - (A - 1 - a.val)))) ∧
            (x.val = a.val ↔ y.val = B - 1 - (A - 1 - a.val)) ∧
            (x.val < a.val ↔ y.val < B - 1 - (A - 1 - a.val)) ∧
            (x.val ≤ a.val → gapEq d (a.val - x.val) (B - 1 - (A - 1 - a.val) - y.val)) := by
          intro x y hxy
          have h1 : A - 1 - x.val < 2 * tk + 1 ∨ B - 1 - y.val < 2 * tk + 1 →
              A - 1 - x.val = B - 1 - y.val := htk1 ▸ hxy
          refine ⟨⟨fun he => by have := h1 (Or.inl (by omega)); omega,
                   fun he => by have := h1 (Or.inr (by omega)); omega⟩,
                  ⟨fun hlt => by have := h1 (Or.inl (by omega)); omega,
                   fun hlt => by have := h1 (Or.inr (by omega)); omega⟩,
                  fun hle hor => by have := h1 (Or.inl (by omega)); omega,
                  ⟨fun he => by have := h1 (Or.inl (by omega)); omega,
                   fun he => by have := h1 (Or.inr (by omega)); omega⟩,
                  ⟨fun hlt => by
                     by_cases hx2 : A - 1 - x.val < 2 * tk + 1
                     · have := h1 (Or.inl hx2); omega
                     · by_cases hy2 : B - 1 - y.val < 2 * tk + 1
                       · have := h1 (Or.inr hy2); omega
                       · omega,
                   fun hlt => by
                     by_cases hx2 : A - 1 - x.val < 2 * tk + 1
                     · have := h1 (Or.inl hx2); omega
                     · by_cases hy2 : B - 1 - y.val < 2 * tk + 1
                       · have := h1 (Or.inr hy2); omega
                       · omega⟩,
                  fun hle hor => by
                     by_cases hx2 : A - 1 - x.val < 2 * tk + 1
                     · have := h1 (Or.inl hx2); omega
                     · by_cases hy2 : B - 1 - y.val < 2 * tk + 1
                       · have := h1 (Or.inr hy2); omega
                       · omega⟩
        cases i with
        | zero =>
          cases j with
          | zero => simp [gapEq]
          | succ j =>
            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ]
            have hj := h.2.1 j
            cases hxj : xs[j]? <;> cases hyj : ys[j]? <;> try trivial
            rw [hxj, hyj] at hj
            have hp := hpair _ _ hj.2
            exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
        | succ i =>
          cases j with
          | zero =>
            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ]
            have hi := h.2.1 i
            cases hxi : xs[i]? <;> cases hyi : ys[i]? <;> try trivial
            rw [hxi, hyi] at hi
            have hp := hpair _ _ hi.2
            exact ⟨hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩
          | succ j =>
            simp only [List.getElem?_cons_succ]
            have hij := h.2.2 i j
            cases hxi : xs[i]? <;> cases hxj : xs[j]? <;> cases hyi : ys[i]? <;> cases hyj : ys[j]? <;> try trivial
            rw [hxi, hxj, hyi, hyj] at hij
            exact ⟨hij.1, hij.2.1, fun hle => gapEq_mono (by omega) (hij.2.2 hle)⟩
    -- Case 3: `tk ≤ a.val` and `tk ≤ A - 1 - a.val`
    · by_cases hnear : ∃ i : Nat, ∃ (ax : Fin A) (by_ : Fin B),
          xs[i]? = some ax ∧ ys[i]? = some by_ ∧
          ((ax.val ≤ a.val ∧ a.val - ax.val < d) ∨ (a.val ≤ ax.val ∧ ax.val - a.val < d))
      · obtain ⟨i₀, ax₀, by₀, hax₀, hby₀, hclose₀⟩ := hnear
        have hi₀_end := h.2.1 i₀
        rw [hax₀, hby₀, htk1] at hi₀_end
        have hb_val_bounds : (if a.val ≥ ax₀.val then by₀.val + (a.val - ax₀.val)
            else by₀.val - (ax₀.val - a.val)) < B ∧
            (a.val < ax₀.val → ax₀.val - a.val ≤ by₀.val) := by
          rcases hclose₀ with ⟨hle, hlt⟩ | ⟨hle, hlt⟩
          · have hright : B - 1 - by₀.val ≥ tk := by
              by_cases hc : B - 1 - by₀.val < 2 * tk + 1
              · have := hi₀_end.2 (Or.inr hc); omega
              · omega
            split <;> omega
          · have hleft : by₀.val ≥ tk := by
              by_cases hc : by₀.val < 2 * tk + 1
              · have := hi₀_end.1 (Or.inr hc); omega
              · omega
            split <;> omega
        let bval := if a.val ≥ ax₀.val then by₀.val + (a.val - ax₀.val)
                    else by₀.val - (ax₀.val - a.val)
        refine ⟨⟨bval, hb_val_bounds.1⟩, ?_⟩
        have hb_rel : (a.val ≥ ax₀.val → bval = by₀.val + (a.val - ax₀.val)) ∧
                      (a.val < ax₀.val → bval + (ax₀.val - a.val) = by₀.val) := by
          constructor <;> intro hc
          · simp [bval, hc]
          · have hnot : ¬ a.val ≥ ax₀.val := by omega
            simp only [bval, hnot, ↓reduceIte]; have := hb_val_bounds.2 hc; omega
        refine ⟨by simp [h.1], fun i => ?_, fun i j => ?_⟩
        · cases i with
          | zero =>
            simp only [List.getElem?_cons_zero]
            refine ⟨fun hor => ?_, fun hor => ?_⟩
            · have hleft_b : bval ≥ tk := by
                rcases hclose₀ with ⟨hle, _⟩ | ⟨hle, _⟩
                · have := hb_rel.1 hle
                  by_cases hc : by₀.val < 2 * tk + 1
                  · have := hi₀_end.1 (Or.inr hc); omega
                  · omega
                · by_cases hlt' : a.val < ax₀.val
                  · have := hb_rel.2 hlt'
                    by_cases hc : by₀.val < 2 * tk + 1
                    · have := hi₀_end.1 (Or.inr hc); omega
                    · omega
                  · have := hb_rel.1 (by omega)
                    by_cases hc : by₀.val < 2 * tk + 1
                    · have := hi₀_end.1 (Or.inr hc); omega
                    · omega
              omega
            · have hright_b : B - 1 - bval ≥ tk := by
                rcases hclose₀ with ⟨hle, _⟩ | ⟨hle, _⟩
                · have := hb_rel.1 hle
                  by_cases hc : B - 1 - by₀.val < 2 * tk + 1
                  · have := hi₀_end.2 (Or.inr hc); omega
                  · omega
                · by_cases hlt' : a.val < ax₀.val
                  · have := hb_rel.2 hlt'
                    by_cases hc : B - 1 - by₀.val < 2 * tk + 1
                    · have := hi₀_end.2 (Or.inr hc); omega
                    · omega
                  · have := hb_rel.1 (by omega)
                    by_cases hc : B - 1 - by₀.val < 2 * tk + 1
                    · have := hi₀_end.2 (Or.inr hc); omega
                    · omega
              omega
          | succ i =>
            simp only [List.getElem?_cons_succ]
            have hi := h.2.1 i
            cases hxi : xs[i]? <;> cases hyi : ys[i]? <;> try trivial
            rw [hxi, hyi] at hi
            exact ⟨gapEq_mono (by omega) hi.1, gapEq_mono (by omega) hi.2⟩
        · have hpair : ∀ (x : Fin A) (y : Fin B),
              (ax₀.val = x.val ↔ by₀.val = y.val) →
              (ax₀.val < x.val ↔ by₀.val < y.val) →
              (ax₀.val ≤ x.val → gapEq (2 * d) (x.val - ax₀.val) (y.val - by₀.val)) →
              (x.val = ax₀.val ↔ y.val = by₀.val) →
              (x.val < ax₀.val ↔ y.val < by₀.val) →
              (x.val ≤ ax₀.val → gapEq (2 * d) (ax₀.val - x.val) (by₀.val - y.val)) →
              (a.val = x.val ↔ bval = y.val) ∧
              (a.val < x.val ↔ bval < y.val) ∧
              (a.val ≤ x.val → gapEq d (x.val - a.val) (y.val - bval)) ∧
              (x.val = a.val ↔ y.val = bval) ∧
              (x.val < a.val ↔ y.val < bval) ∧
              (x.val ≤ a.val → gapEq d (a.val - x.val) (bval - y.val)) := by
            intro x y h1 h2 h3 h4 h5 h6
            rcases hclose₀ with ⟨hle0, hlt0⟩ | ⟨hle0, hlt0⟩
            · have hbe := hb_rel.1 hle0
              refine ⟨⟨fun he => by have := h3 (by omega) (Or.inl (by omega)); omega,
                       fun he => by have := h3 (by omega) (Or.inr (by omega)); omega⟩,
                      ⟨fun hl => by
                         by_cases hax : ax₀.val ≤ x.val
                         · by_cases hxd : x.val - ax₀.val < 2 * d
                           · have := h3 hax (Or.inl hxd); omega
                           · by_cases hyd : y.val - by₀.val < 2 * d
                             · have := h3 hax (Or.inr hyd); omega
                             · have := h2.mp (by omega); omega
                         · omega,
                       fun hl => by
                         by_cases hax : ax₀.val ≤ x.val
                         · by_cases hxd : x.val - ax₀.val < 2 * d
                           · have := h3 hax (Or.inl hxd); omega
                           · by_cases hyd : y.val - by₀.val < 2 * d
                             · have := h3 hax (Or.inr hyd); omega
                             · omega
                         · have := h5.mpr (by omega); omega⟩,
                      fun hle hor => by
                        have := h3 (by omega) (by rcases hor with z1 | z2; exact Or.inl (by omega); exact Or.inr (by omega))
                        omega,
                      ⟨fun he => by
                         by_cases hax : ax₀.val ≤ x.val
                         · have := h3 hax (Or.inl (by omega)); omega
                         · have := h6 (by omega) (Or.inl (by omega)); omega,
                       fun he => by
                         by_cases hby : by₀.val ≤ y.val
                         · have := h3 (by have := mt h5.mp (by omega); omega) (Or.inr (by omega)); omega
                         · have := h6 (by have := h5.mpr (by omega); omega) (Or.inr (by omega)); omega⟩,
                      ⟨fun hl => by
                         by_cases hax : ax₀.val ≤ x.val
                         · have := h3 hax (Or.inl (by omega)); omega
                         · have := h5.mp (by omega); omega,
                       fun hl => by
                         by_cases hby : by₀.val ≤ y.val
                         · have := h3 (by have := mt h5.mp (by omega); omega) (Or.inr (by omega)); omega
                         · have := h5.mpr (by omega); omega⟩,
                      fun hle hor => by
                         by_cases hax : ax₀.val ≤ x.val
                         · have := h3 hax (Or.inl (by omega)); omega
                         · have hby_lt : y.val < by₀.val := h5.mp (by omega)
                           have := h6 (by omega) (by rcases hor with z1 | z2; exact Or.inl (by omega); exact Or.inr (by omega)); omega⟩
            · have hbe : (a.val < ax₀.val → bval + (ax₀.val - a.val) = by₀.val) ∧
                         (a.val = ax₀.val → bval = by₀.val) :=
                ⟨hb_rel.2, fun he => by rw [he] at hb_rel; have := hb_rel.1 (Nat.le_refl _); omega⟩
              refine ⟨⟨fun he => by
                         by_cases hax : x.val ≤ ax₀.val
                         · have := h6 hax (Or.inl (by omega)); omega
                         · have := h3 (by omega) (Or.inl (by omega)); omega,
                       fun he => by
                         by_cases hby : y.val ≤ by₀.val
                         · have := h6 (by have := mt h2.mp (by omega); omega) (Or.inr (by omega)); omega
                         · have := h3 (by have := mt h2.mp (by omega); omega) (Or.inr (by omega)); omega⟩,
                      ⟨fun hl => by
                         by_cases hax : x.val ≤ ax₀.val
                         · have := h6 hax (Or.inl (by omega)); omega
                         · have := h2.mp (by omega); omega,
                       fun hl => by
                         by_cases hby : y.val ≤ by₀.val
                         · have := h6 (by have := mt h2.mp (by omega); omega) (Or.inr (by omega)); omega
                         · have := h2.mpr (by omega); omega⟩,
                      fun hle hor => by
                         have hb_le_by : bval ≤ by₀.val := by
                           by_cases hlt' : a.val < ax₀.val
                           · have := hbe.1 hlt'; omega
                           · have heq : a.val = ax₀.val := by omega
                             have := hbe.2 heq; omega
                         by_cases hax : x.val ≤ ax₀.val
                         · have := h6 hax (Or.inl (by omega)); omega
                         · have hby_ge : by₀.val ≤ y.val := Nat.le_of_lt (h2.mp (by omega))
                           have := h3 (by omega) (by rcases hor with z1 | z2; exact Or.inl (by omega); exact Or.inr (by omega)); omega,
                      ⟨fun he => by have := h6 (by omega) (Or.inl (by omega)); omega,
                       fun he => by have := h6 (by omega) (Or.inr (by omega)); omega⟩,
                      ⟨fun hl => by
                         by_cases hax : x.val ≤ ax₀.val
                         · by_cases hxd : ax₀.val - x.val < 2 * d
                           · have := h6 hax (Or.inl hxd); omega
                           · by_cases hyd : by₀.val - y.val < 2 * d
                             · have := h6 hax (Or.inr hyd); omega
                             · have := h5.mp (by omega); omega
                         · omega,
                       fun hl => by
                         by_cases hax : x.val ≤ ax₀.val
                         · by_cases hxd : ax₀.val - x.val < 2 * d
                           · have := h6 hax (Or.inl hxd); omega
                           · by_cases hyd : by₀.val - y.val < 2 * d
                             · have := h6 hax (Or.inr hyd); omega
                             · omega
                         · have := h2.mpr (by omega); omega⟩,
                      fun hle hor => by
                         have := h6 (by omega) (by rcases hor with z1 | z2; exact Or.inl (by omega); exact Or.inr (by omega))
                         omega⟩
          cases i with
          | zero =>
            cases j with
            | zero => simp [gapEq]
            | succ j =>
              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ]
              have hij := h.2.2 i₀ j
              rw [hax₀, hby₀, hd2] at hij
              cases hxj : xs[j]? <;> cases hyj : ys[j]? <;> try trivial
              rw [hxj, hyj] at hij
              have hij2 := h.2.2 j i₀
              rw [hxj, hyj, hax₀, hby₀, hd2] at hij2
              have hp := hpair _ _ hij.1 hij.2.1 hij.2.2 hij2.1 hij2.2.1 hij2.2.2
              exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
          | succ i =>
            cases j with
            | zero =>
              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ]
              have hij := h.2.2 i₀ i
              rw [hax₀, hby₀, hd2] at hij
              cases hxi : xs[i]? <;> cases hyi : ys[i]? <;> try trivial
              rw [hxi, hyi] at hij
              have hij2 := h.2.2 i i₀
              rw [hxi, hyi, hax₀, hby₀, hd2] at hij2
              have hp := hpair _ _ hij.1 hij.2.1 hij.2.2 hij2.1 hij2.2.1 hij2.2.2
              exact ⟨hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩
            | succ j =>
              simp only [List.getElem?_cons_succ]
              have hij := h.2.2 i j
              cases hxi : xs[i]? <;> cases hxj : xs[j]? <;> cases hyi : ys[i]? <;> cases hyj : ys[j]? <;> try trivial
              rw [hxi, hxj, hyi, hyj] at hij
              exact ⟨hij.1, hij.2.1, fun hle => gapEq_mono (by omega) (hij.2.2 hle)⟩
      -- Case 3b: `a` is at distance `≥ d` from ALL elements of `xs`, and `≥ tk` from `0` and `A - 1`!
      · have hfar : ∀ i : Nat, ∀ ax : Fin A, xs[i]? = some ax →
            (ax.val < a.val ∧ d ≤ a.val - ax.val) ∨ (a.val < ax.val ∧ d ≤ ax.val - a.val) := by
          intro i ax hxi
          have hylt : i < ys.length := by rw [← h.1]; exact (List.getElem?_eq_some_iff.mp hxi).1
          cases hyi : ys[i]? with
          | none => rw [List.getElem?_eq_none_iff] at hyi; omega
          | some by_ =>
          by_cases hle : ax.val ≤ a.val
          · by_cases hlt : a.val - ax.val < d
            · exact absurd ⟨i, ax, by_, hxi, hyi, Or.inl ⟨hle, hlt⟩⟩ hnear
            · left; refine ⟨by omega, by omega⟩
          · by_cases hlt : ax.val - a.val < d
            · exact absurd ⟨i, ax, by_, hxi, hyi, Or.inr ⟨by omega, hlt⟩⟩ hnear
            · right; refine ⟨by omega, by omega⟩
        let Lb : Nat := match bestLeft xs ys a xs.length with | some (_, _, lb) => lb.val | none => 0
        let Rb : Nat := match bestRight xs ys a xs.length with | some (_, _, rb) => rb.val | none => B - 1
        let bval := match bestLeft xs ys a xs.length with | some (_, _, lb) => lb.val + d | none => tk
        have hb_lt_B : bval < B ∧ bval ≥ tk ∧ B - 1 - bval ≥ tk ∧
            (bestLeft xs ys a xs.length = none → Lb = 0 ∧ (∀ i < xs.length, ∀ x : Fin A, xs[i]? = some x → a.val < x.val)) ∧
            (∀ idx La Lb', bestLeft xs ys a xs.length = some (idx, La, Lb') →
              bval - Lb'.val = d ∧ La.val < a.val ∧ d ≤ a.val - La.val ∧
              (∀ i < xs.length, ∀ x : Fin A, xs[i]? = some x → x.val < a.val → x.val ≤ La.val)) ∧
            (bestRight xs ys a xs.length = none → Rb = B - 1 ∧ (∀ i < xs.length, ∀ x : Fin A, xs[i]? = some x → x.val < a.val)) ∧
            (∀ idx Ra Rb', bestRight xs ys a xs.length = some (idx, Ra, Rb') →
              Rb'.val - bval ≥ d ∧ a.val < Ra.val ∧ d ≤ Ra.val - a.val ∧
              (∀ i < xs.length, ∀ x : Fin A, xs[i]? = some x → a.val < x.val → Ra.val ≤ x.val)) := by
          have hLspec := bestLeft_spec xs ys a h.1 xs.length (Nat.le_refl _)
          have hRspec := bestRight_spec xs ys a h.1 xs.length (Nat.le_refl _)
          have htk_d' : T k + 1 = 2 ^ k := htk_d
          have hB_tk' : 2 * T k + 2 ≤ B := hB_tk
          cases hBL : bestLeft xs ys a xs.length with
          | none =>
            rw [hBL] at hLspec
            cases hBR : bestRight xs ys a xs.length with
            | none =>
              rw [hBR] at hRspec
              simp only [bval, Lb, Rb, hBL, hBR, tk, d]
              refine ⟨by omega, Nat.le_refl _, by omega, ?_, ?_, ?_, ?_⟩
              · intro _
                refine ⟨trivial, fun i hi x hx => ?_⟩
                rcases hfar i x hx with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact absurd h1 (Nat.not_lt.mpr (hLspec i hi x hx))
                · exact h1
              · intro _ _ _ he; cases he
              · intro _
                refine ⟨trivial, fun i hi x hx => ?_⟩
                rcases hfar i x hx with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact h1
                · exact absurd h1 (Nat.not_lt.mpr (hRspec i hi x hx))
              · intro _ _ _ he; cases he
            | some pR =>
              rcases pR with ⟨iR, Ra, Rb'⟩
              rw [hBR] at hRspec
              have hRa := hfar iR Ra hRspec.2.1
              have hRa_gt := hRspec.2.2.2.1
              have hR_end := h.2.1 iR
              rw [hRspec.2.1, hRspec.2.2.1, htk1] at hR_end
              have hRb_lt := Rb'.isLt
              have hRb_ge : 2 * T k + 1 ≤ Rb'.val := by
                dsimp only [tk] at hR_end
                by_cases hc : Rb'.val < 2 * T k + 1
                · have := hR_end.1 (Or.inr hc); omega
                · omega
              simp only [bval, Lb, Rb, hBL, hBR, tk, d]
              refine ⟨by omega, Nat.le_refl _, by omega, ?_, ?_, ?_, ?_⟩
              · intro _
                refine ⟨trivial, fun i hi x hx => ?_⟩
                rcases hfar i x hx with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact absurd h1 (Nat.not_lt.mpr (hLspec i hi x hx))
                · exact h1
              · intro _ _ _ he; cases he
              · intro he; cases he
              · intro _ _ _ he
                rcases he with ⟨rfl, rfl, rfl⟩
                exact ⟨by omega, hRa_gt, by dsimp only [d] at hRa; omega, hRspec.2.2.2.2⟩
          | some pL =>
            rcases pL with ⟨iL, La, Lb'⟩
            rw [hBL] at hLspec
            have hLa := hfar iL La hLspec.2.1
            have hLa_lt := hLspec.2.2.2.1
            have hL_end := h.2.1 iL
            rw [hLspec.2.1, hLspec.2.2.1, htk1] at hL_end
            have hLb_lt := Lb'.isLt
            have hLb_le : 2 * T k + 1 ≤ B - 1 - Lb'.val := by
              dsimp only [tk] at hL_end
              by_cases hc : B - 1 - Lb'.val < 2 * T k + 1
              · have := hL_end.2 (Or.inr hc); omega
              · omega
            cases hBR : bestRight xs ys a xs.length with
            | none =>
              rw [hBR] at hRspec
              have h_step : ∀ (lb b t : Nat), lb < b → 2 * t + 1 ≤ b - 1 - lb →
                  lb + (t + 1) < b ∧ t ≤ lb + (t + 1) ∧ t ≤ b - 1 - (lb + (t + 1)) := by intros; omega
              have hs := h_step Lb'.val B (T k) hLb_lt hLb_le
              rw [htk_d'] at hs
              simp only [bval, Lb, Rb, hBL, hBR, tk, d]
              refine ⟨hs.1, hs.2.1, hs.2.2, ?_, ?_, ?_, ?_⟩
              · intro he; cases he
              · intro _ _ _ he
                rcases he with ⟨rfl, rfl, rfl⟩
                exact ⟨Nat.add_sub_cancel_left _ _, hLa_lt, by dsimp only [d] at hLa; omega, hLspec.2.2.2.2⟩
              · intro _
                refine ⟨trivial, fun i hi x hx => ?_⟩
                rcases hfar i x hx with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact h1
                · exact absurd h1 (Nat.not_lt.mpr (hRspec i hi x hx))
              · intro _ _ _ he; cases he
            | some pR =>
              rcases pR with ⟨iR, Ra, Rb'⟩
              rw [hBR] at hRspec
              have hRa := hfar iR Ra hRspec.2.1
              have hRa_gt := hRspec.2.2.2.1
              have hRb_lt := Rb'.isLt
              have hLR := h.2.2 iL iR
              rw [hLspec.2.1, hRspec.2.1, hLspec.2.2.1, hRspec.2.2.1, hd2] at hLR
              have hlt_b : Lb'.val < Rb'.val := hLR.2.1.mp (by omega)
              have hgap_LR : 2 * 2 ^ k ≤ Rb'.val - Lb'.val := by
                dsimp only [d] at hLR
                by_cases hc : Rb'.val - Lb'.val < 2 * 2 ^ k
                · have := hLR.2.2 (by omega) (Or.inr hc); omega
                · omega
              have h_step2 : ∀ (lb rb b t : Nat), rb < b → 2 * (t + 1) ≤ rb - lb → lb < rb →
                  lb + (t + 1) < b ∧ t ≤ lb + (t + 1) ∧ t ≤ b - 1 - (lb + (t + 1)) ∧ t + 1 ≤ rb - (lb + (t + 1)) := by
                intros; omega
              have hgap_t : 2 * (T k + 1) ≤ Rb'.val - Lb'.val := htk_d'.symm ▸ hgap_LR
              have hs := h_step2 Lb'.val Rb'.val B (T k) hRb_lt hgap_t hlt_b
              rw [htk_d'] at hs
              simp only [bval, Lb, Rb, hBL, hBR, tk, d]
              refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_, ?_, ?_, ?_⟩
              · intro he; cases he
              · intro _ _ _ he
                rcases he with ⟨rfl, rfl, rfl⟩
                exact ⟨Nat.add_sub_cancel_left _ _, hLa_lt, by dsimp only [d] at hLa; omega, hLspec.2.2.2.2⟩
              · intro he; cases he
              · intro _ _ _ he
                rcases he with ⟨rfl, rfl, rfl⟩
                exact ⟨hs.2.2.2, hRa_gt, by dsimp only [d] at hRa; omega, hRspec.2.2.2.2⟩
        have hgap_b := hb_lt_B.2.2.2
        refine ⟨⟨bval, hb_lt_B.1⟩, ?_⟩
        have hb_rel_i : ∀ (i : Nat) (x : Fin A) (y : Fin B),
            xs[i]? = some x → ys[i]? = some y →
            (x.val < a.val → bval - y.val ≥ d ∧ y.val < bval) ∧
            (a.val < x.val → y.val - bval ≥ d ∧ bval < y.val) := by
          intro i x y hxi hyi
          have hilt : i < xs.length := (List.getElem?_eq_some_iff.mp hxi).1
          constructor
          · intro hxa
            cases hBL : bestLeft xs ys a xs.length with
            | none => exact absurd hxa (Nat.not_lt.mpr (by have := hgap_b.1 hBL; exact Nat.le_of_lt (this.2 i hilt x hxi)))
            | some p =>
              rcases p with ⟨iL, La, Lb'⟩
              have hL1 := hgap_b.2.1 iL La Lb' hBL
              have hxa_le : x.val ≤ La.val := hL1.2.2.2 i hilt x hxi hxa
              have hLsp := bestLeft_spec xs ys a h.1 xs.length (Nat.le_refl _)
              rw [hBL] at hLsp
              have hix := h.2.2 i iL
              rw [hxi, hLsp.2.1, hyi, hLsp.2.2.1] at hix
              have hy_le : y.val ≤ Lb'.val := by
                by_cases heq : x.val = La.val
                · exact Nat.le_of_eq (hix.1.mp heq)
                · exact Nat.le_of_lt (hix.2.1.mp (by omega))
              have hb_eq := hgap_b.2.1 iL La Lb' hBL
              omega
          · intro hax
            cases hBR : bestRight xs ys a xs.length with
            | none => exact absurd hax (Nat.not_lt.mpr (by have := hgap_b.2.2.1 hBR; exact Nat.le_of_lt (this.2 i hilt x hxi)))
            | some p =>
              rcases p with ⟨iR, Ra, Rb'⟩
              have hR1 := hgap_b.2.2.2 iR Ra Rb' hBR
              have hax_le : Ra.val ≤ x.val := hR1.2.2.2 i hilt x hxi hax
              have hRsp := bestRight_spec xs ys a h.1 xs.length (Nat.le_refl _)
              rw [hBR] at hRsp
              have hix := h.2.2 iR i
              rw [hRsp.2.1, hxi, hRsp.2.2.1, hyi] at hix
              have hy_ge : Rb'.val ≤ y.val := by
                by_cases heq : Ra.val = x.val
                · exact Nat.le_of_eq (hix.1.mp heq)
                · exact Nat.le_of_lt (hix.2.1.mp (by omega))
              have hb_ge := hgap_b.2.2.2 iR Ra Rb' hBR
              omega
        refine ⟨by simp [h.1], fun i => ?_, fun i j => ?_⟩
        · cases i with
          | zero =>
            simp only [List.getElem?_cons_zero]
            exact ⟨fun hor => by rcases hor with h1 | h2 <;> omega,
                   fun hor => by rcases hor with h1 | h2 <;> omega⟩
          | succ i =>
            simp only [List.getElem?_cons_succ]
            have hi := h.2.1 i
            cases hxi : xs[i]? <;> cases hyi : ys[i]? <;> try trivial
            rw [hxi, hyi] at hi
            exact ⟨gapEq_mono (by omega) hi.1, gapEq_mono (by omega) hi.2⟩
        · cases i with
          | zero =>
            cases j with
            | zero => simp [gapEq]
            | succ j =>
              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ]
              cases hxj : xs[j]? <;> cases hyj : ys[j]? <;> try trivial
              rename_i x y
              have hrel := hb_rel_i j x y hxj hyj
              dsimp only
              rcases hfar j x hxj with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have := hrel.1 h1
                exact ⟨by omega, by omega, fun hle => by omega⟩
              · have := hrel.2 h1
                exact ⟨by omega, by omega, fun hle hor => by rcases hor with z1 | z2 <;> omega⟩
          | succ i =>
            cases j with
            | zero =>
              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ]
              cases hxi : xs[i]? <;> cases hyi : ys[i]? <;> try trivial
              rename_i x y
              have hrel := hb_rel_i i x y hxi hyi
              dsimp only
              rcases hfar i x hxi with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have := hrel.1 h1
                exact ⟨by omega, by omega, fun hle hor => by rcases hor with z1 | z2 <;> omega⟩
              · have := hrel.2 h1
                exact ⟨by omega, by omega, fun hle => by omega⟩
            | succ j =>
              simp only [List.getElem?_cons_succ]
              have hij := h.2.2 i j
              cases hxi : xs[i]? <;> cases hxj : xs[j]? <;> cases hyi : ys[i]? <;> cases hyj : ys[j]? <;> try trivial
              rw [hxi, hxj, hyi, hyj] at hij
              exact ⟨hij.1, hij.2.1, fun hle => gapEq_mono (by omega) (hij.2.2 hle)⟩

theorem closeK_implies_efEquiv {A B : Nat} : ∀ (k : Nat), 2 ^ k ≤ A → 2 ^ k ≤ B →
    ∀ {xs : List (Fin A)} {ys : List (Fin B)},
      CloseK A B k xs ys → EFEquiv A B k xs ys := by
  intro k
  induction k with
  | zero => intro _ _ xs ys h; exact closeK_to_partialIso h
  | succ k ih =>
    intro hA hB xs ys h
    have hA' : 2 ^ k ≤ A := Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ k)) hA
    have hB' : 2 ^ k ≤ B := Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ k)) hB
    refine ⟨closeK_to_partialIso h, fun a => ?_, fun b => ?_⟩
    · obtain ⟨b, hb⟩ := closeK_step hA hB h a
      exact ⟨b, ih hA' hB' hb⟩
    · obtain ⟨a, ha⟩ := closeK_step hB hA (closeK_symm h) b
      exact ⟨a, ih hA' hB' (closeK_symm ha)⟩

/-- **Evenness is Not First-Order Definable (`even_not_fo_definable`)**:
    No `FOForm` sentence `φ` can satisfy `φ.eval n [] = true ↔ n % 2 = 0` for all `n`. -/
theorem even_not_fo_definable (φ : FOForm) :
    ¬ (∀ n : Nat, φ.eval n [] = true ↔ n % 2 = 0) := by
  intro heven
  let k := φ.qrank
  let A := 2 ^ (k + 1)
  let B := 2 ^ (k + 1) + 1
  have hA : 2 ^ k ≤ A := by dsimp [A]; rw [Nat.pow_succ]; omega
  have hB : 2 ^ k ≤ B := by omega
  have hclose : CloseK A B k [] [] := ⟨rfl, fun _ => trivial, fun _ _ => trivial⟩
  have hEF := closeK_implies_efEquiv k hA hB hclose
  have heq := ef_implies_fo_equiv φ (Nat.le_refl k) hEF
  have hA_even : A % 2 = 0 := by dsimp [A]; rw [Nat.pow_succ]; omega
  have hB_odd : B % 2 = 1 := by dsimp [B]; rw [Nat.pow_succ]; omega
  have h1 := (heven A).mpr hA_even
  rw [heq] at h1
  have h2 := (heven B).mp h1
  omega

end ComplexityTheory.EhrenfeuchtFraisse

#print axioms ComplexityTheory.EhrenfeuchtFraisse.ef_implies_fo_equiv
#print axioms ComplexityTheory.EhrenfeuchtFraisse.closeK_implies_efEquiv
#print axioms ComplexityTheory.EhrenfeuchtFraisse.even_not_fo_definable
