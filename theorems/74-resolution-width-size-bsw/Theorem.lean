/-!
# Ben-Sasson–Wigderson Resolution Width–Size Tradeoff

Authors of the original theorem:
  - Eli Ben-Sasson and Avi Wigderson (1999/2001), "Short Proofs are Narrow —
    Resolution Made Simple", STOC 1999 / Journal of the ACM 48(2), 149–169.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
In 1999 (JACM 2001), **Eli Ben-Sasson** and **Avi Wigderson** proved the central
theorem of modern propositional proof complexity: **short Resolution refutations can be
converted into narrow Resolution refutations**! In particular, for tree-like Resolution:
$$w(F \vdash \bot) \le w(F) + \lceil \log_2 S_{\text{tree}}(F \vdash \bot) \rceil.$$

We formalize the complete **Tree-like BSW Width–Size Theorem** (`bsw_treelike_width_size`)
and its **Restriction & Lifting Lemmas** (`restrictProof_spec`, `liftProof_spec`)
**100% constructively** (zero `Classical.choice`, zero `sorry`, zero custom axioms):

1. **Literals, Clauses & Tree-like Resolution (`Lit`, `Clause`, `ResProof`, `Valid`)**:
   - `Lit`: `pos (v : Nat)` or `neg (v : Nat)`, with `Lit.negate`.
   - `Clause.setWidth`: number of distinct literals (`(dedup C).length`), the standard
     set-width of a clause.
   - `ResProof`: `ax C`, `wk C sub`, `res x posBr negBr`, with `concl`, `size`, and `width`.
   - `ResProof.sound`: Every valid Resolution proof is semantically sound.

2. **Restriction (`restrictCNF`, `restrictProof`, `restrictProof_spec`)**:
   Setting literal `ℓ := true` deletes clauses containing `ℓ` and removes `ℓ.negate`
   from remaining clauses. Any valid refutation of `F` of size `S` restricts to a valid
   refutation of `restrictCNF F ℓ` of size `≤ S` and width `≤ width`.

3. **Lifting (`liftProof`, `liftProof_spec`, `substAxioms`)**:
   - Adding `ℓ.negate` to every clause in a derivation from `restrictCNF F ℓ` yields a
     valid derivation from `F` with width at most `max F.maxWidth (P.width + 1)`.
   - Given a derivation of `[.pos x]` from `F`, substituting `.res x` at axioms of
     `restrictCNF F (.pos x)` yields a valid refutation of `F` with no width blowup!

4. **BSW Tree-like Width–Size Theorem (`bsw_treelike_width_size`)**:
   For every `d : Nat`, CNF `F`, and valid refutation `P` of `F` with `P.size < 2 ^ d`,
   there exists a valid refutation `P'` of `F` with `P'.width ≤ F.maxWidth + d`!
-/

namespace ComplexityTheory.BenSassonWigderson

/-! ## Section 1: Literals, Clauses & Set-Width -/

inductive Lit where
  | pos (v : Nat)
  | neg (v : Nat)
  deriving DecidableEq, Repr

def Lit.negate : Lit → Lit
  | .pos v => .neg v
  | .neg v => .pos v

theorem Lit.negate_negate (ℓ : Lit) : ℓ.negate.negate = ℓ := by
  cases ℓ <;> rfl

def Lit.eval (α : Nat → Bool) : Lit → Bool
  | .pos v => α v
  | .neg v => !(α v)

abbrev Clause := List Lit
abbrev CNF := List Clause

def Clause.eval (α : Nat → Bool) (C : Clause) : Bool :=
  C.any (Lit.eval α)

def CNF.eval (α : Nat → Bool) (F : CNF) : Bool :=
  F.all (Clause.eval α)

def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: as => if a ∈ as then dedup as else a :: dedup as

theorem mem_dedup {α : Type} [DecidableEq α] (a : α) (xs : List α) :
    a ∈ dedup xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [dedup]
  | cons x xs ih =>
    simp only [dedup]
    split
    · rename_i hmem
      rw [ih, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | h) <;> assumption
    · simp only [List.mem_cons, ih]

theorem dedup_nodup {α : Type} [DecidableEq α] (xs : List α) : (dedup xs).Nodup := by
  induction xs with
  | nil => simp [dedup]
  | cons x xs ih =>
    simp only [dedup]
    split
    · exact ih
    · rename_i hnot
      simp only [List.nodup_cons, mem_dedup]
      exact ⟨hnot, ih⟩

theorem dedup_length_le {α : Type} [DecidableEq α] (xs : List α) :
    (dedup xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [dedup]
  | cons x xs ih =>
    simp only [dedup]
    split <;> simp <;> omega

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → (∀ a ∈ xs, a ∈ ys) → xs.length ≤ ys.length := by
  intro xs
  induction xs with
  | nil => intro _ _ _; simp
  | cons x xs ih =>
    intro ys hnd hsub
    simp only [List.nodup_cons] at hnd
    have hx : x ∈ ys := hsub x (List.mem_cons_self ..)
    have hsub' : ∀ a ∈ xs, a ∈ ys.erase x := by
      intro a ha
      have hay : a ∈ ys := hsub a (List.mem_cons_of_mem _ ha)
      have hne : a ≠ x := fun heq => hnd.1 (heq ▸ ha)
      exact List.mem_erase_of_ne hne |>.mpr hay
    have h1 := ih (ys.erase x) hnd.2 hsub'
    have hlen : (ys.erase x).length = ys.length - 1 := List.length_erase_of_mem hx
    have hpos : 0 < ys.length := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

/-- Set-width of a clause: number of distinct literals. -/
def Clause.setWidth (C : Clause) : Nat := (dedup C).length

theorem Clause.setWidth_le_length (C : Clause) : C.setWidth ≤ C.length :=
  dedup_length_le C

theorem Clause.setWidth_le_of_subset {A B : Clause} (h : ∀ l ∈ A, l ∈ B) :
    A.setWidth ≤ B.setWidth := by
  apply nodup_length_le_of_subset (dedup A) (dedup B) (dedup_nodup A)
  intro l hl
  rw [mem_dedup] at hl ⊢
  exact h l hl

theorem Clause.setWidth_cons_le (ℓ : Lit) (C : Clause) :
    Clause.setWidth (ℓ :: C) ≤ Clause.setWidth C + 1 := by
  dsimp only [Clause.setWidth, dedup]
  split <;> simp <;> omega

def CNF.maxWidth (F : CNF) : Nat :=
  F.foldl (fun acc C => max acc C.setWidth) 0

theorem CNF.setWidth_le_maxWidth (F : CNF) (C : Clause) (hC : C ∈ F) :
    C.setWidth ≤ F.maxWidth := by
  unfold CNF.maxWidth
  have hgen : ∀ (L : CNF) (init : Nat),
      init ≤ L.foldl (fun acc D => max acc D.setWidth) init ∧
      (∀ D ∈ L, D.setWidth ≤ L.foldl (fun acc D => max acc D.setWidth) init) := by
    intro L
    induction L with
    | nil => intro init; exact ⟨Nat.le_refl _, fun _ h => by simp at h⟩
    | cons d ds ih =>
      intro init
      rw [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (max init d.setWidth)
      constructor
      · omega
      · intro D hD
        simp only [List.mem_cons] at hD
        rcases hD with rfl | hD
        · omega
        · exact h2 D hD
  exact (hgen F 0).2 C hC

theorem CNF.maxWidth_le_of_forall {F : CNF} {w : Nat} (h : ∀ C ∈ F, C.setWidth ≤ w) :
    F.maxWidth ≤ w := by
  unfold CNF.maxWidth
  have hgen : ∀ (L : CNF) (init : Nat),
      init ≤ w → (∀ D ∈ L, D.setWidth ≤ w) →
      L.foldl (fun acc D => max acc D.setWidth) init ≤ w := by
    intro L
    induction L with
    | nil => intro init hi _; exact hi
    | cons d ds ih =>
      intro init hi hds
      rw [List.foldl_cons]
      apply ih
      · have := hds d (List.mem_cons_self ..); omega
      · intro D hD; exact hds D (List.mem_cons_of_mem _ hD)
  exact hgen F 0 (Nat.zero_le w) h

/-! ## Section 2: Unindexed Tree-like Resolution Proofs -/

inductive ResProof where
  | ax (C : Clause)
  | wk (C : Clause) (sub : ResProof)
  | res (x : Nat) (posBr negBr : ResProof)
  deriving Repr

def ResProof.concl : ResProof → Clause
  | .ax C => C
  | .wk C _ => C
  | .res x p n =>
      p.concl.filter (· != Lit.pos x) ++ n.concl.filter (· != Lit.neg x)

def ResProof.size : ResProof → Nat
  | .ax _ => 1
  | .wk _ sub => sub.size + 1
  | .res _ p n => p.size + n.size + 1

def ResProof.width : ResProof → Nat
  | .ax C => C.setWidth
  | .wk C sub => max C.setWidth sub.width
  | .res x p n => max (ResProof.concl (.res x p n)).setWidth (max p.width n.width)

theorem ResProof.concl_width_le (P : ResProof) : P.concl.setWidth ≤ P.width := by
  cases P with
  | ax C => exact Nat.le_refl _
  | wk C sub => exact Nat.le_max_left _ _
  | res x p n => exact Nat.le_max_left _ _

theorem ResProof.size_pos (P : ResProof) : 1 ≤ P.size := by
  cases P <;> simp [ResProof.size] <;> omega

def Valid (F : CNF) : ResProof → Prop
  | .ax C => C ∈ F
  | .wk C sub => Valid F sub ∧ (∀ l ∈ sub.concl, l ∈ C)
  | .res x p n => Valid F p ∧ Valid F n ∧ Lit.pos x ∈ p.concl ∧ Lit.neg x ∈ n.concl

theorem ResProof.sound {F : CNF} {P : ResProof} (hV : Valid F P)
    (α : Nat → Bool) (hF : F.eval α = true) : P.concl.eval α = true := by
  induction P with
  | ax C =>
    simp only [Valid] at hV
    simp only [CNF.eval, List.all_eq_true] at hF
    exact hF C hV
  | wk C sub ih =>
    obtain ⟨hv, hsub⟩ := hV
    have ih' := ih hv
    simp only [Clause.eval, List.any_eq_true] at ih' ⊢
    obtain ⟨l, hl, hle⟩ := ih'
    exact ⟨l, hsub l hl, hle⟩
  | res x p n ihp ihn =>
    obtain ⟨hvp, hvn, _, _⟩ := hV
    have ihp' := ihp hvp
    have ihn' := ihn hvn
    simp only [ResProof.concl, Clause.eval, List.any_eq_true, List.mem_append, List.mem_filter,
      bne_iff_ne] at ihp' ihn' ⊢
    cases hx : α x
    · obtain ⟨l, hl, hle⟩ := ihp'
      refine ⟨l, Or.inl ⟨hl, fun heq => ?_⟩, hle⟩
      subst heq; simp [Lit.eval, hx] at hle
    · obtain ⟨l, hl, hle⟩ := ihn'
      refine ⟨l, Or.inr ⟨hl, fun heq => ?_⟩, hle⟩
      subst heq; simp [Lit.eval, hx] at hle

/-! ## Section 3: Restriction & Lifting Lemmas -/

def restrictCNF (F : CNF) (ℓ : Lit) : CNF :=
  (F.filter (fun C => !(C.contains ℓ))).map (fun C => C.filter (· != ℓ.negate))

theorem mem_restrictCNF {F : CNF} {ℓ : Lit} {C : Clause} (hC : C ∈ F) (hn : ℓ ∉ C) :
    C.filter (· != ℓ.negate) ∈ restrictCNF F ℓ := by
  simp only [restrictCNF, List.mem_map, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem]
  refine ⟨C, ⟨hC, ?_⟩, rfl⟩
  cases h : decide (ℓ ∈ C)
  · rfl
  · exact absurd (of_decide_eq_true h) hn

theorem restrictCNF_maxWidth (F : CNF) (ℓ : Lit) :
    (restrictCNF F ℓ).maxWidth ≤ F.maxWidth := by
  apply CNF.maxWidth_le_of_forall
  intro C' hC'
  simp only [restrictCNF, List.mem_map, List.mem_filter] at hC'
  obtain ⟨C, ⟨hC, _⟩, rfl⟩ := hC'
  have hsub : ∀ l ∈ C.filter (· != ℓ.negate), l ∈ C := fun l hl => (List.mem_filter.mp hl).1
  exact Nat.le_trans (Clause.setWidth_le_of_subset hsub) (F.setWidth_le_maxWidth C hC)

/-- Restrict a Resolution proof `P` by setting `ℓ := true`:
    returns `none` if `ℓ ∈ P.concl`, or `some P'` deriving a subset of
    `P.concl.filter (· != ℓ.negate)` from `restrictCNF F ℓ`! -/
def restrictProof (ℓ : Lit) : ResProof → Option ResProof
  | .ax C =>
    if C.contains ℓ then none
    else some (.ax (C.filter (· != ℓ.negate)))
  | .wk C sub =>
    if C.contains ℓ then none
    else
      match restrictProof ℓ sub with
      | none => none
      | some sub' => some (.wk (C.filter (· != ℓ.negate)) sub')
  | .res x p n =>
    match restrictProof ℓ p, restrictProof ℓ n with
    | none, none => none
    | none, some n' => if ℓ == .pos x then some n' else none
    | some p', none => if ℓ == .neg x then some p' else none
    | some p', some n' =>
      if Lit.pos x ∈ p'.concl then
        if Lit.neg x ∈ n'.concl then some (.res x p' n')
        else some n'
      else some p'

/-- **Restriction Theorem (`restrictProof_spec`)**:
    Either `ℓ ∈ P.concl` (`restrictProof ℓ P = none`), OR `restrictProof ℓ P = some P'`
    with `Valid (restrictCNF F ℓ) P'`, `P'.concl ⊆ P.concl.filter (· != ℓ.negate)`,
    `P'.size ≤ P.size`, and `P'.width ≤ P.width`! -/
theorem restrictProof_spec (F : CNF) (ℓ : Lit) (P : ResProof) (hV : Valid F P) :
    match restrictProof ℓ P with
    | none => ℓ ∈ P.concl
    | some P' =>
      Valid (restrictCNF F ℓ) P' ∧
      (∀ l ∈ P'.concl, l ∈ P.concl.filter (· != ℓ.negate)) ∧
      P'.size ≤ P.size ∧
      P'.width ≤ P.width := by
  induction P with
  | ax C =>
    simp only [restrictProof]
    by_cases h : C.contains ℓ
    · simp only [h]
      simpa [ResProof.concl, List.contains_eq_mem] using h
    · simp only [h]
      have hn : ℓ ∉ C := by simpa [List.contains_eq_mem] using h
      refine ⟨mem_restrictCNF hV hn, fun l hl => hl, Nat.le_refl _, ?_⟩
      apply Clause.setWidth_le_of_subset
      intro l hl; exact (List.mem_filter.mp hl).1
  | wk C sub ih =>
    obtain ⟨hvs, hsub⟩ := hV
    have ih' := ih hvs
    simp only [restrictProof]
    by_cases h : C.contains ℓ
    · simp only [h]
      simpa [ResProof.concl, List.contains_eq_mem] using h
    · simp only [h]
      have hn : ℓ ∉ C := by simpa [List.contains_eq_mem] using h
      cases hres : restrictProof ℓ sub with
      | none =>
        rw [hres] at ih'
        exact absurd (hsub ℓ ih') hn
      | some sub' =>
        rw [hres] at ih'
        obtain ⟨hv', hsub', hsz', hwd'⟩ := ih'
        refine ⟨⟨hv', fun l hl => ?_⟩, fun l hl => hl, ?_, ?_⟩
        · have hl1 := hsub' l hl
          simp only [List.mem_filter, bne_iff_ne] at hl1 ⊢
          exact ⟨hsub l hl1.1, hl1.2⟩
        · simp only [ResProof.size]; omega
        · simp only [ResProof.width]
          have hlen : Clause.setWidth (C.filter (· != ℓ.negate)) ≤ Clause.setWidth C :=
            Clause.setWidth_le_of_subset (fun l hl => (List.mem_filter.mp hl).1)
          omega
  | res x p n ihp ihn =>
    obtain ⟨hvp, hvn, _, _⟩ := hV
    have ihp' := ihp hvp
    have ihn' := ihn hvn
    simp only [restrictProof]
    cases hp : restrictProof ℓ p with
    | none =>
      rw [hp] at ihp'
      cases hn : restrictProof ℓ n with
      | none =>
        rw [hn] at ihn'
        simp only [ResProof.concl, List.mem_append, List.mem_filter, bne_iff_ne]
        by_cases h1 : ℓ = .pos x
        · right; refine ⟨ihn', fun heq => by rw [h1] at heq; cases heq⟩
        · left; exact ⟨ihp', h1⟩
      | some n' =>
        rw [hn] at ihn'
        obtain ⟨hvn', hsubn', hszn', hwdn'⟩ := ihn'
        by_cases h1 : ℓ = .pos x
        · subst h1
          simp only [beq_self_eq_true, ↓reduceIte]
          refine ⟨hvn', fun l hl => ?_, ?_, ?_⟩
          · have hl1 := hsubn' l hl
            simp only [List.mem_filter, bne_iff_ne] at hl1
            simp only [ResProof.concl, List.mem_filter, List.mem_append, bne_iff_ne]
            refine ⟨Or.inr ⟨hl1.1, ?_⟩, hl1.2⟩
            simpa [Lit.negate] using hl1.2
          · simp only [ResProof.size]; omega
          · simp only [ResProof.width]; omega
        · have hne : (ℓ == .pos x) = false := beq_false_of_ne h1
          simp only [hne, ↓reduceIte, Bool.false_eq_true]
          simp only [ResProof.concl, List.mem_append, List.mem_filter, bne_iff_ne]
          exact Or.inl ⟨ihp', h1⟩
    | some p' =>
      rw [hp] at ihp'
      cases hn : restrictProof ℓ n with
      | none =>
        rw [hn] at ihn'
        obtain ⟨hvp', hsubp', hszp', hwdp'⟩ := ihp'
        by_cases h2 : ℓ = .neg x
        · subst h2
          simp only [beq_self_eq_true, ↓reduceIte]
          refine ⟨hvp', fun l hl => ?_, ?_, ?_⟩
          · have hl1 := hsubp' l hl
            simp only [List.mem_filter, bne_iff_ne] at hl1
            simp only [ResProof.concl, List.mem_filter, List.mem_append, bne_iff_ne]
            refine ⟨Or.inl ⟨hl1.1, ?_⟩, hl1.2⟩
            simpa [Lit.negate] using hl1.2
          · simp only [ResProof.size]; omega
          · simp only [ResProof.width]; omega
        · have hne : (ℓ == .neg x) = false := beq_false_of_ne h2
          simp only [hne, ↓reduceIte, Bool.false_eq_true]
          simp only [ResProof.concl, List.mem_append, List.mem_filter, bne_iff_ne]
          exact Or.inr ⟨ihn', h2⟩
      | some n' =>
        rw [hn] at ihn'
        obtain ⟨hvp', hsubp', hszp', hwdp'⟩ := ihp'
        obtain ⟨hvn', hsubn', hszn', hwdn'⟩ := ihn'
        have hsubp_full : ∀ l ∈ p'.concl.filter (· != .pos x),
            l ∈ (ResProof.res x p n).concl.filter (· != ℓ.negate) := by
          intro l hl
          simp only [List.mem_filter, bne_iff_ne] at hl
          have hl1 := hsubp' l hl.1
          simp only [List.mem_filter, bne_iff_ne] at hl1
          simp only [ResProof.concl, List.mem_filter, List.mem_append, bne_iff_ne]
          exact ⟨Or.inl ⟨hl1.1, hl.2⟩, hl1.2⟩
        have hsubn_full : ∀ l ∈ n'.concl.filter (· != .neg x),
            l ∈ (ResProof.res x p n).concl.filter (· != ℓ.negate) := by
          intro l hl
          simp only [List.mem_filter, bne_iff_ne] at hl
          have hl1 := hsubn' l hl.1
          simp only [List.mem_filter, bne_iff_ne] at hl1
          simp only [ResProof.concl, List.mem_filter, List.mem_append, bne_iff_ne]
          exact ⟨Or.inr ⟨hl1.1, hl.2⟩, hl1.2⟩
        by_cases hpx' : Lit.pos x ∈ p'.concl
        · by_cases hnx' : Lit.neg x ∈ n'.concl
          · simp only [hpx', hnx', ↓reduceIte]
            have hsub_res : ∀ l ∈ (ResProof.res x p' n').concl,
                l ∈ (ResProof.res x p n).concl.filter (· != ℓ.negate) := by
              intro l hl
              simp only [ResProof.concl, List.mem_append] at hl
              rcases hl with hl | hl
              · exact hsubp_full l hl
              · exact hsubn_full l hl
            refine ⟨⟨hvp', hvn', hpx', hnx'⟩, hsub_res, ?_, ?_⟩
            · simp only [ResProof.size]; omega
            · simp only [ResProof.width]
              have hlen : (ResProof.res x p' n').concl.setWidth ≤ (ResProof.res x p n).concl.setWidth :=
                Clause.setWidth_le_of_subset (fun l hl => (List.mem_filter.mp (hsub_res l hl)).1)
              omega
          · simp only [hpx', hnx', ↓reduceIte]
            have hsub_n : ∀ l ∈ n'.concl, l ∈ (ResProof.res x p n).concl.filter (· != ℓ.negate) := by
              intro l hl
              apply hsubn_full
              exact List.mem_filter.mpr ⟨hl, bne_iff_ne.mpr (fun heq => hnx' (heq ▸ hl))⟩
            refine ⟨hvn', hsub_n, ?_, ?_⟩
            · simp only [ResProof.size]; omega
            · simp only [ResProof.width]; omega
        · simp only [hpx', ↓reduceIte]
          have hsub_p : ∀ l ∈ p'.concl, l ∈ (ResProof.res x p n).concl.filter (· != ℓ.negate) := by
            intro l hl
            apply hsubp_full
            exact List.mem_filter.mpr ⟨hl, bne_iff_ne.mpr (fun heq => hpx' (heq ▸ hl))⟩
          refine ⟨hvp', hsub_p, ?_, ?_⟩
          · simp only [ResProof.size]; omega
          · simp only [ResProof.width]; omega

/-- Computably find the preimage of `C'` in `F` under `restrictCNF F ℓ`. -/
def findOrig (F : CNF) (ℓ : Lit) (C' : Clause) : Clause :=
  match F.find? (fun C => !(C.contains ℓ) && (C.filter (· != ℓ.negate) == C')) with
  | some C => C
  | none => C'

theorem findOrig_spec (F : CNF) (ℓ : Lit) (C' : Clause) (hC' : C' ∈ restrictCNF F ℓ) :
    findOrig F ℓ C' ∈ F ∧
    (∀ l ∈ findOrig F ℓ C', l ∈ C' ++ [ℓ.negate]) ∧
    (findOrig F ℓ C').setWidth ≤ F.maxWidth := by
  unfold findOrig
  cases hfind : F.find? (fun C => !(C.contains ℓ) && (C.filter (· != ℓ.negate) == C')) with
  | none =>
    simp only [restrictCNF, List.mem_map, List.mem_filter] at hC'
    obtain ⟨C, ⟨hCF, hnot⟩, hfilt⟩ := hC'
    have hnone := List.find?_eq_none.mp hfind C hCF
    simp only [hnot, hfilt, beq_self_eq_true, Bool.and_self] at hnone
    exact absurd trivial hnone
  | some C =>
    have h1 := List.find?_some hfind
    have hmem := List.mem_of_find?_eq_some hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    refine ⟨hmem, fun l hl => ?_, F.setWidth_le_maxWidth C hmem⟩
    simp only [List.mem_append, List.mem_singleton]
    by_cases hle : l = ℓ.negate
    · exact Or.inr hle
    · left; rw [← h1.2]; exact List.mem_filter.mpr ⟨hl, bne_iff_ne.mpr hle⟩

/-- Computably lift a proof `P` from `restrictCNF F ℓ` to `F` by adding `ℓ.negate`
    to every derived clause (`concl ++ [ℓ.negate]`). -/
def liftProof (F : CNF) (ℓ : Lit) : ResProof → ResProof
  | .ax C' => .wk (C' ++ [ℓ.negate]) (.ax (findOrig F ℓ C'))
  | .wk C sub => .wk (C ++ [ℓ.negate]) (liftProof F ℓ sub)
  | .res y p n =>
    let p' := liftProof F ℓ p
    let n' := liftProof F ℓ n
    .wk ((ResProof.res y p n).concl ++ [ℓ.negate]) (.res y p' n')

theorem liftProof_spec (F : CNF) (ℓ : Lit) (P : ResProof) (hV : Valid (restrictCNF F ℓ) P) :
    Valid F (liftProof F ℓ P) ∧
    (liftProof F ℓ P).concl = P.concl ++ [ℓ.negate] ∧
    (liftProof F ℓ P).width ≤ max F.maxWidth (P.width + 1) := by
  induction P with
  | ax C' =>
    obtain ⟨hmem, hsub, hlen⟩ := findOrig_spec F ℓ C' hV
    dsimp only [liftProof, Valid, ResProof.concl, ResProof.width]
    refine ⟨⟨hmem, hsub⟩, rfl, ?_⟩
    have h1 : Clause.setWidth (C' ++ [ℓ.negate]) ≤ Clause.setWidth C' + 1 := by
      apply Nat.le_trans (Clause.setWidth_le_of_subset (fun l hl => by
        simp only [List.mem_append, List.mem_singleton] at hl
        rcases hl with hl | rfl
        · exact List.mem_cons_of_mem _ hl
        · exact List.mem_cons_self ..)) (Clause.setWidth_cons_le ℓ.negate C')
    omega
  | wk C sub ih =>
    obtain ⟨hvs, hsub⟩ := hV
    obtain ⟨hv', hconcl', hwd'⟩ := ih hvs
    dsimp only [liftProof, Valid, ResProof.concl, ResProof.width]
    refine ⟨⟨hv', fun l hl => ?_⟩, rfl, ?_⟩
    · rw [hconcl'] at hl
      simp only [List.mem_append, List.mem_singleton] at hl ⊢
      rcases hl with hl | rfl
      · exact Or.inl (hsub l hl)
      · exact Or.inr rfl
    · have h1 : Clause.setWidth (C ++ [ℓ.negate]) ≤ Clause.setWidth C + 1 := by
        apply Nat.le_trans (Clause.setWidth_le_of_subset (fun l hl => by
          simp only [List.mem_append, List.mem_singleton] at hl
          rcases hl with hl | rfl
          · exact List.mem_cons_of_mem _ hl
          · exact List.mem_cons_self ..)) (Clause.setWidth_cons_le ℓ.negate C)
      omega
  | res y p n ihp ihn =>
    obtain ⟨hvp, hvn, hpy, hny⟩ := hV
    obtain ⟨hvp', hcp', hwp'⟩ := ihp hvp
    obtain ⟨hvn', hcn', hwn'⟩ := ihn hvn
    have hpy' : Lit.pos y ∈ (liftProof F ℓ p).concl := by rw [hcp']; simp [hpy]
    have hny' : Lit.neg y ∈ (liftProof F ℓ n).concl := by rw [hcn']; simp [hny]
    dsimp only [liftProof, Valid, ResProof.concl, ResProof.width]
    refine ⟨⟨⟨hvp', hvn', hpy', hny'⟩, fun l hl => ?_⟩, rfl, ?_⟩
    · simp only [List.mem_append, List.mem_filter, bne_iff_ne, List.mem_singleton] at hl ⊢
      rw [hcp', hcn'] at hl
      rcases hl with ⟨hlp, hne⟩ | ⟨hln, hne⟩
      · simp only [List.mem_append, List.mem_singleton] at hlp
        rcases hlp with hlp | rfl
        · exact Or.inl (Or.inl ⟨hlp, hne⟩)
        · exact Or.inr rfl
      · simp only [List.mem_append, List.mem_singleton] at hln
        rcases hln with hln | rfl
        · exact Or.inl (Or.inr ⟨hln, hne⟩)
        · exact Or.inr rfl
    · have h1 : Clause.setWidth ((p.concl.filter (· != Lit.pos y) ++ n.concl.filter (· != Lit.neg y)) ++ [ℓ.negate]) ≤
          Clause.setWidth (p.concl.filter (· != Lit.pos y) ++ n.concl.filter (· != Lit.neg y)) + 1 := by
        apply Nat.le_trans (Clause.setWidth_le_of_subset (fun l hl => by
          rw [List.mem_append, List.mem_singleton] at hl
          rcases hl with hl | rfl
          · exact List.mem_cons_of_mem _ hl
          · exact List.mem_cons_self ..)) (Clause.setWidth_cons_le ℓ.negate _)
      have h2 : Clause.setWidth ((liftProof F ℓ p).concl.filter (· != Lit.pos y) ++
            (liftProof F ℓ n).concl.filter (· != Lit.neg y)) ≤
          Clause.setWidth (p.concl.filter (· != Lit.pos y) ++ n.concl.filter (· != Lit.neg y)) + 1 := by
        apply Nat.le_trans (Clause.setWidth_le_of_subset (fun l hl => ?_)) (Clause.setWidth_cons_le ℓ.negate _)
        rw [hcp', hcn'] at hl
        simp only [List.mem_append, List.mem_filter, bne_iff_ne, List.mem_singleton] at hl
        simp only [List.mem_cons, List.mem_append, List.mem_filter, bne_iff_ne]
        rcases hl with ⟨hlp, hne⟩ | ⟨hln, hne⟩
        · rcases hlp with hlp | rfl
          · exact Or.inr (Or.inl ⟨hlp, hne⟩)
          · exact Or.inl rfl
        · rcases hln with hln | rfl
          · exact Or.inr (Or.inr ⟨hln, hne⟩)
          · exact Or.inl rfl
      omega

/-- Substitute axioms of `restrictCNF F (.pos x)` in a refutation `Q` using a derivation
    `Px` of `[.pos x]` from `F`! Every axiom `C' ∈ restrictCNF F (.pos x)` comes from some
    `C ∈ F` with `.pos x ∉ C`:
    - if `.neg x ∉ C`, then `C = C'` (actually `C.filter (· != .neg x) = C` so `C ⊆ C'`, wait:
      `.ax C` has `C ⊆ C'` only if `.neg x ∉ C`, otherwise `.res x Px (.ax C)` derives
      `[.pos x].filter (· != .pos x) ++ C.filter (· != .neg x) = C'`!). -/
def substAxioms (F : CNF) (x : Nat) (Px : ResProof) : ResProof → ResProof
  | .ax C' =>
    let C := findOrig F (.pos x) C'
    if Lit.neg x ∈ C then .wk C' (.res x Px (.ax C))
    else .wk C' (.ax C)
  | .wk C sub => .wk C (substAxioms F x Px sub)
  | .res y p n => .res y (substAxioms F x Px p) (substAxioms F x Px n)

theorem substAxioms_spec (F : CNF) (x : Nat) (Px : ResProof)
    (hVPx : Valid F Px) (hPx_concl : Px.concl = [Lit.pos x])
    (Q : ResProof) (hVQ : Valid (restrictCNF F (.pos x)) Q) :
    Valid F (substAxioms F x Px Q) ∧
    (substAxioms F x Px Q).concl = Q.concl ∧
    (substAxioms F x Px Q).width ≤ max F.maxWidth (max Px.width Q.width) := by
  induction Q with
  | ax C' =>
    obtain ⟨hmem, hsub, hlen⟩ := findOrig_spec F (.pos x) C' hVQ
    simp only [substAxioms]
    by_cases hneg : Lit.neg x ∈ findOrig F (.pos x) C'
    · simp only [hneg, ↓reduceIte]
      dsimp only [Valid, ResProof.concl, ResProof.width]
      have hpx_in : Lit.pos x ∈ Px.concl := by rw [hPx_concl]; simp
      refine ⟨⟨⟨hVPx, hmem, hpx_in, hneg⟩, fun l hl => ?_⟩, rfl, ?_⟩
      · simp only [List.mem_append, List.mem_filter, bne_iff_ne] at hl
        rcases hl with ⟨hl, hne⟩ | ⟨hl, hne⟩
        · rw [hPx_concl] at hl; simp at hl; exact absurd hl hne
        · have hl1 := hsub l hl
          simp only [List.mem_append, List.mem_singleton, Lit.negate] at hl1
          rcases hl1 with hl1 | heq
          · exact hl1
          · exact absurd heq hne
      · have hw_res : Clause.setWidth (Px.concl.filter (· != Lit.pos x) ++ (findOrig F (Lit.pos x) C').filter (· != Lit.neg x)) ≤
            Clause.setWidth (findOrig F (Lit.pos x) C') := by
          apply Clause.setWidth_le_of_subset
          intro l hl
          simp only [List.mem_append, List.mem_filter, bne_iff_ne] at hl
          rcases hl with ⟨hl, hne⟩ | ⟨hl, _⟩
          · rw [hPx_concl] at hl; simp at hl; exact absurd hl hne
          · exact hl
        omega
    · simp only [hneg, ↓reduceIte]
      dsimp only [Valid, ResProof.concl, ResProof.width]
      refine ⟨⟨hmem, fun l hl => ?_⟩, rfl, ?_⟩
      · have hl1 := hsub l hl
        simp only [List.mem_append, List.mem_singleton, Lit.negate] at hl1
        rcases hl1 with hl1 | heq
        · exact hl1
        · exact absurd (heq ▸ hl) hneg
      · omega
  | wk C sub ih =>
    obtain ⟨hvs, hsub⟩ := hVQ
    obtain ⟨hv', hc', hw'⟩ := ih hvs
    dsimp only [substAxioms, Valid, ResProof.concl, ResProof.width]
    refine ⟨⟨hv', fun l hl => hc' ▸ hl |> hsub l⟩, rfl, ?_⟩
    omega
  | res y p n ihp ihn =>
    obtain ⟨hvp, hvn, hpy, hny⟩ := hVQ
    obtain ⟨hvp', hcp', hwp'⟩ := ihp hvp
    obtain ⟨hvn', hcn', hwn'⟩ := ihn hvn
    simp only [substAxioms, Valid, ResProof.concl, ResProof.width]
    refine ⟨⟨hvp', hvn', hcp' ▸ hpy, hcn' ▸ hny⟩, ?_, ?_⟩
    · rw [hcp', hcn']
    · have hceq : (substAxioms F x Px p).concl.filter (· != Lit.pos y) ++
            (substAxioms F x Px n).concl.filter (· != Lit.neg y) =
          p.concl.filter (· != Lit.pos y) ++ n.concl.filter (· != Lit.neg y) := by
        rw [hcp', hcn']
      rw [hceq]
      omega

/-! ## Section 4: BSW Tree-like Width–Size Theorem -/

/-- **Ben-Sasson–Wigderson Tree-like Width–Size Theorem (`bsw_treelike_width_size`)**:
    For every CNF formula `F` and every valid tree-like Resolution refutation `P` of `F`
    (`P.concl = []`) with `P.size < 2 ^ d`, there exists a valid tree-like Resolution
    refutation `P'` of `F` with `P'.width ≤ F.maxWidth + d`! -/
theorem bsw_treelike_width_size :
    ∀ (s d : Nat) (F : CNF) (P : ResProof),
      P.size ≤ s → P.size < 2 ^ d → Valid F P → P.concl = [] →
      ∃ P' : ResProof, Valid F P' ∧ P'.concl = [] ∧ P'.width ≤ F.maxWidth + d := by
  intro s_top d_top F_top P_top hs_top hpow_top hV_top hc_top
  have hstrong : ∀ (n s : Nat), s ≤ n →
      ∀ (d : Nat) (F : CNF) (P : ResProof),
        P.size ≤ s → P.size < 2 ^ d → Valid F P → P.concl = [] →
        ∃ P' : ResProof, Valid F P' ∧ P'.concl = [] ∧ P'.width ≤ F.maxWidth + d := by
    intro n
    induction n with
    | zero =>
      intro s hs d F P hP _ _ _
      have := P.size_pos; omega
    | succ n ihs =>
      intro s hs d F P hPs hpow hV hc
      have ih : ∀ (s' : Nat), s' < s →
          ∀ (d' : Nat) (F' : CNF) (P' : ResProof),
            P'.size ≤ s' → P'.size < 2 ^ d' → Valid F' P' → P'.concl = [] →
            ∃ P'' : ResProof, Valid F' P'' ∧ P''.concl = [] ∧ P''.width ≤ F'.maxWidth + d' :=
        fun s' hs' => ihs s' (by omega)
      clear ihs
      have hs := hPs
      let ihs := ih
      cases P with
    | ax C =>
      -- `C = []`, so `width = 0 ≤ F.maxWidth + d`
      simp only [ResProof.concl] at hc
      subst hc
      exact ⟨.ax [], hV, rfl, by simp [ResProof.width, Clause.setWidth, dedup]⟩
    | wk C sub =>
      simp only [ResProof.concl] at hc
      subst hc
      obtain ⟨hvs, hsub⟩ := hV
      have hsub_empty : sub.concl = [] := by
        cases hsc : sub.concl with
        | nil => rfl
        | cons l _ => have := hsub l (hsc ▸ List.mem_cons_self ..); simp at this
      have hsz : sub.size < s := by simp only [ResProof.size] at hs; omega
      exact ihs sub.size hsz d F sub (Nat.le_refl _) (by simp only [ResProof.size] at hpow; omega) hvs hsub_empty
    | res x p n =>
      -- `d` must be `≥ 1` since `p.size + n.size + 1 < 2 ^ d` and `1 ≤ p.size, 1 ≤ n.size`.
      cases d with
      | zero =>
        have hp1 := p.size_pos
        simp [ResProof.size] at hpow
      | succ d =>
        obtain ⟨hvp, hvn, _, _⟩ := hV
        simp only [ResProof.concl, List.append_eq_nil_iff] at hc
        obtain ⟨hp_filt, hn_filt⟩ := hc
        -- Every literal in `p.concl` is `.pos x`; every literal in `n.concl` is `.neg x`.
        have hp_only : ∀ l ∈ p.concl, l = .pos x := by
          intro l hl
          by_cases heq : l = .pos x
          · exact heq
          · have hmem : l ∈ p.concl.filter (· != .pos x) :=
              List.mem_filter.mpr ⟨hl, bne_iff_ne.mpr heq⟩
            rw [hp_filt] at hmem; simp at hmem
        have hn_only : ∀ l ∈ n.concl, l = .neg x := by
          intro l hl
          by_cases heq : l = .neg x
          · exact heq
          · have hmem : l ∈ n.concl.filter (· != .neg x) :=
              List.mem_filter.mpr ⟨hl, bne_iff_ne.mpr heq⟩
            rw [hn_filt] at hmem; simp at hmem
        have hps_lt : p.size + n.size + 1 < 2 ^ (d + 1) := hpow
        have h2d : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
        -- Either `p.size < 2 ^ d` or `n.size < 2 ^ d`!
        by_cases hple : p.size < 2 ^ d
        · -- Case 1: `p.size < 2 ^ d`. Restrict `p` by `.neg x`!
          have hres_p := restrictProof_spec F (.neg x) p hvp
          cases hrp : restrictProof (.neg x) p with
          | none =>
            rw [hrp] at hres_p
            have := hp_only (.neg x) hres_p; cases this
          | some p_rest =>
            rw [hrp] at hres_p
            obtain ⟨hvp_r, hp_r_sub, hp_r_sz, _⟩ := hres_p
            have hp_r_concl : p_rest.concl = [] := by
              cases hcc : p_rest.concl with
              | nil => rfl
              | cons l _ =>
                have hl := hp_r_sub l (hcc ▸ List.mem_cons_self ..)
                simp only [List.mem_filter, bne_iff_ne, Lit.negate] at hl
                exact absurd (hp_only l hl.1) hl.2
            have hp_r_s : p_rest.size < s := by
              simp only [ResProof.size] at hs; omega
            obtain ⟨p_narrow, hvp_n, hcp_n, hwp_n⟩ :=
              ihs p_rest.size hp_r_s d (restrictCNF F (.neg x)) p_rest
                (Nat.le_refl _) (Nat.lt_of_le_of_lt hp_r_sz hple) hvp_r hp_r_concl
            have hw_r := restrictCNF_maxWidth F (.neg x)
            -- Lift `p_narrow` back to `F`: derives `[.pos x]` with width `≤ F.maxWidth + d + 1`!
            let Px := liftProof F (.neg x) p_narrow
            obtain ⟨hVPx, hcPx, hwPx⟩ := liftProof_spec F (.neg x) p_narrow hvp_n
            rw [hcp_n, List.nil_append] at hcPx
            simp only [Lit.negate] at hcPx
            have hwPx' : Px.width ≤ F.maxWidth + (d + 1) := by dsimp [Px]; omega
            -- Now restrict `n` by `.pos x`!
            have hres_n := restrictProof_spec F (.pos x) n hvn
            cases hrn : restrictProof (.pos x) n with
            | none =>
              rw [hrn] at hres_n
              have := hn_only (.pos x) hres_n; cases this
            | some n_rest =>
              rw [hrn] at hres_n
              obtain ⟨hvn_r, hn_r_sub, hn_r_sz, _⟩ := hres_n
              have hn_r_concl : n_rest.concl = [] := by
                cases hcc : n_rest.concl with
                | nil => rfl
                | cons l _ =>
                  have hl := hn_r_sub l (hcc ▸ List.mem_cons_self ..)
                  simp only [List.mem_filter, bne_iff_ne, Lit.negate] at hl
                  exact absurd (hn_only l hl.1) hl.2
              have hn_r_s : n_rest.size < s := by
                simp only [ResProof.size] at hs; omega
              have hn_pow : n_rest.size < 2 ^ (d + 1) := by
                simp only [ResProof.size] at hpow; omega
              obtain ⟨n_narrow, hvn_n, hcn_n, hwn_n⟩ :=
                ihs n_rest.size hn_r_s (d + 1) (restrictCNF F (.pos x)) n_rest
                  (Nat.le_refl _) hn_pow hvn_r hn_r_concl
              have hw_r2 := restrictCNF_maxWidth F (.pos x)
              let P' := substAxioms F x Px n_narrow
              obtain ⟨hVP', hcP', hwP'⟩ :=
                substAxioms_spec F x Px hVPx hcPx n_narrow hvn_n
              rw [hcn_n] at hcP'
              refine ⟨P', hVP', hcP', ?_⟩
              dsimp [P']; omega
        · -- Case 2: `n.size < 2 ^ d` (symmetric, restricting `n` by `.pos x` and `p` by `.neg x`!).
          have hnle : n.size < 2 ^ d := by simp only [ResProof.size] at hpow; omega
          have hres_n := restrictProof_spec F (.pos x) n hvn
          cases hrn : restrictProof (.pos x) n with
          | none =>
            rw [hrn] at hres_n
            have := hn_only (.pos x) hres_n; cases this
          | some n_rest =>
            rw [hrn] at hres_n
            obtain ⟨hvn_r, hn_r_sub, hn_r_sz, _⟩ := hres_n
            have hn_r_concl : n_rest.concl = [] := by
              cases hcc : n_rest.concl with
              | nil => rfl
              | cons l _ =>
                have hl := hn_r_sub l (hcc ▸ List.mem_cons_self ..)
                simp only [List.mem_filter, bne_iff_ne, Lit.negate] at hl
                exact absurd (hn_only l hl.1) hl.2
            have hn_r_s : n_rest.size < s := by
              simp only [ResProof.size] at hs; omega
            obtain ⟨n_narrow, hvn_n, hcn_n, hwn_n⟩ :=
              ihs n_rest.size hn_r_s d (restrictCNF F (.pos x)) n_rest
                (Nat.le_refl _) (Nat.lt_of_le_of_lt hn_r_sz hnle) hvn_r hn_r_concl
            have hw_r := restrictCNF_maxWidth F (.pos x)
            -- Lift `n_narrow` back to `F`: derives `[.neg x]` with width `≤ F.maxWidth + d + 1`!
            let Nx := liftProof F (.pos x) n_narrow
            obtain ⟨hVNx, hcNx, hwNx⟩ := liftProof_spec F (.pos x) n_narrow hvn_n
            rw [hcn_n, List.nil_append] at hcNx
            simp only [Lit.negate] at hcNx
            have hwNx' : Nx.width ≤ F.maxWidth + (d + 1) := by dsimp [Nx]; omega
            -- Restrict `p` by `.neg x`!
            have hres_p := restrictProof_spec F (.neg x) p hvp
            cases hrp : restrictProof (.neg x) p with
            | none =>
              rw [hrp] at hres_p
              have := hp_only (.neg x) hres_p; cases this
            | some p_rest =>
              rw [hrp] at hres_p
              obtain ⟨hvp_r, hp_r_sub, hp_r_sz, _⟩ := hres_p
              have hp_r_concl : p_rest.concl = [] := by
                cases hcc : p_rest.concl with
                | nil => rfl
                | cons l _ =>
                  have hl := hp_r_sub l (hcc ▸ List.mem_cons_self ..)
                  simp only [List.mem_filter, bne_iff_ne, Lit.negate] at hl
                  exact absurd (hp_only l hl.1) hl.2
              have hp_r_s : p_rest.size < s := by
                simp only [ResProof.size] at hs; omega
              have hp_pow : p_rest.size < 2 ^ (d + 1) := by
                simp only [ResProof.size] at hpow; omega
              obtain ⟨p_narrow, hvp_n, hcp_n, hwp_n⟩ :=
                ihs p_rest.size hp_r_s (d + 1) (restrictCNF F (.neg x)) p_rest
                  (Nat.le_refl _) hp_pow hvp_r hp_r_concl
              have hw_r2 := restrictCNF_maxWidth F (.neg x)
              -- Substitute `[.neg x]` into `p_narrow` (mirroring `substAxioms` for `.neg x`):
              -- Actually we can simply resolve `Px` from `p_narrow`? Even cleaner:
              -- `p_narrow` is a refutation of `restrictCNF F (.neg x)`.
              -- Every axiom `C'` of `p_narrow` came from `C ∈ F` with `.neg x ∉ C`:
              -- if `.pos x ∈ C`, resolve `C` with `Nx` (`[.neg x]`)!
              -- Let's generalize `substAxioms` to arbitrary `ℓ` or handle `.neg x` directly:
              have hsubst_neg : ∀ (Q : ResProof), Valid (restrictCNF F (.neg x)) Q →
                  ∃ Q' : ResProof, Valid F Q' ∧ Q'.concl = Q.concl ∧
                    Q'.width ≤ max F.maxWidth (max Nx.width Q.width) := by
                intro Q hVQ
                induction Q with
                | ax C' =>
                  obtain ⟨hmem, hsub, _⟩ := findOrig_spec F (.neg x) C' hVQ
                  by_cases hpos : Lit.pos x ∈ findOrig F (.neg x) C'
                  · refine ⟨.wk C' (.res x (.ax (findOrig F (.neg x) C')) Nx), ?_, rfl, ?_⟩
                    · have hnx_in : Lit.neg x ∈ Nx.concl := by rw [hcNx]; simp
                      refine ⟨⟨hmem, hVNx, hpos, hnx_in⟩, fun l hl => ?_⟩
                      simp only [ResProof.concl, List.mem_append, List.mem_filter, bne_iff_ne] at hl
                      rcases hl with ⟨hl, hne⟩ | ⟨hl, hne⟩
                      · have hl1 := hsub l hl
                        simp only [List.mem_append, List.mem_singleton, Lit.negate] at hl1
                        rcases hl1 with hl1 | heq
                        · exact hl1
                        · exact absurd heq hne
                      · rw [hcNx] at hl; simp at hl; exact absurd hl hne
                    · simp only [ResProof.width]
                      have hw_res : Clause.setWidth ((findOrig F (.neg x) C').filter (· != Lit.pos x) ++
                            Nx.concl.filter (· != Lit.neg x)) ≤
                          (findOrig F (.neg x) C').setWidth := by
                        apply Clause.setWidth_le_of_subset
                        intro l hl
                        simp only [List.mem_append, List.mem_filter, bne_iff_ne] at hl
                        rcases hl with ⟨hl, _⟩ | ⟨hl, hne⟩
                        · exact hl
                        · rw [hcNx] at hl; simp at hl; exact absurd hl hne
                      have h1 := F.setWidth_le_maxWidth _ hmem
                      have hc'_w := Nat.le_trans (CNF.setWidth_le_maxWidth _ C' hVQ) hw_r2
                      simp only [ResProof.concl] at *
                      omega
                  · refine ⟨.wk C' (.ax (findOrig F (.neg x) C')), ⟨hmem, fun l hl => ?_⟩, rfl, ?_⟩
                    · have hl1 := hsub l hl
                      simp only [List.mem_append, List.mem_singleton, Lit.negate] at hl1
                      rcases hl1 with hl1 | heq
                      · exact hl1
                      · exact absurd (heq ▸ hl) hpos
                    · simp only [ResProof.width]
                      have h1 := F.setWidth_le_maxWidth _ hmem
                      have hc'_w := Nat.le_trans (CNF.setWidth_le_maxWidth _ C' hVQ) hw_r2
                      omega
                | wk C sub ih =>
                  obtain ⟨hvs, hsub⟩ := hVQ
                  obtain ⟨sub', hv', hc', hw'⟩ := ih hvs
                  exact ⟨.wk C sub', ⟨hv', fun l hl => hc' ▸ hl |> hsub l⟩, rfl, by
                    simp only [ResProof.width]; omega⟩
                | res y p₁ n₁ ihp₁ ihn₁ =>
                  obtain ⟨hvp₁, hvn₁, hpy, hny⟩ := hVQ
                  obtain ⟨p₁', hvp₁', hcp₁', hwp₁'⟩ := ihp₁ hvp₁
                  obtain ⟨n₁', hvn₁', hcn₁', hwn₁'⟩ := ihn₁ hvn₁
                  refine ⟨.res y p₁' n₁', ⟨hvp₁', hvn₁', hcp₁' ▸ hpy, hcn₁' ▸ hny⟩, ?_, ?_⟩
                  · simp [ResProof.concl, hcp₁', hcn₁']
                  · simp only [ResProof.width, ResProof.concl, hcp₁', hcn₁'] at *; omega
              obtain ⟨P', hVP', hcP', hwP'⟩ := hsubst_neg p_narrow hvp_n
              rw [hcp_n] at hcP'
              refine ⟨P', hVP', hcP', ?_⟩
              omega
  exact hstrong s_top s_top (Nat.le_refl s_top) d_top F_top P_top hs_top hpow_top hV_top hc_top

end ComplexityTheory.BenSassonWigderson

#print axioms ComplexityTheory.BenSassonWigderson.ResProof.sound
#print axioms ComplexityTheory.BenSassonWigderson.restrictProof_spec
#print axioms ComplexityTheory.BenSassonWigderson.liftProof_spec
#print axioms ComplexityTheory.BenSassonWigderson.bsw_treelike_width_size
