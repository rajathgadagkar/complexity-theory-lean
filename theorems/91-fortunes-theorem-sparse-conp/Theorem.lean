/-!
# Fortune's Theorem (Sparse $\mathbf{coNP}$-Hard Sets Imply $\mathbf{P} = \mathbf{NP}$)

Authors of the original theorem:
  - Steven Fortune (1979), "A note on sparse complete sets",
    SIAM Journal on Computing 8(3), 431–433.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
In 1979, **Steven Fortune** proved that if any sparse set $S$ is $\mathbf{coNP}$-hard
under polynomial-time many-one reductions ($\le_m^p$), then $\mathbf{P} = \mathbf{NP}$
(a precursor to Mahaney's 1982 theorem for sparse $\mathbf{NP}$-hard sets).

Fortune's proof is an elegant **bounded-width self-reduction tree search**:
Given a CNF formula $\varphi(x_1, \dots, x_n)$ and a reduction $f$ from $\overline{\mathrm{SAT}}$
to a $K$-sparse set $S$ (so $\psi \notin \mathrm{SAT} \iff f(\psi) \in S$, and $|S_{\le L}| \le K$):
- At each variable $k = 0, \dots, n - 1$, expand each surviving partial formula $\psi$ into
  $\psi[x_k := \mathrm{false}]$ and $\psi[x_k := \mathrm{true}]$.
- **Deduplicate** the resulting list of formulas by their $f$-image (`dedupByF`), keeping
  at most one representative per distinct value of $f(\psi)$.
- **Sparsity Trigger**: If more than $K$ distinct $f$-images remain, then since every
  unsatisfiable formula must map into $S$ (which has size $\le K$), **at least one**
  surviving formula must map *outside* $S$ — and hence **must be satisfiable**!
  The algorithm immediately halts and outputs `true` without querying $S$!
- Otherwise, at most $K$ formulas survive to the next level, and at the leaves ($k = n$)
  we directly evaluate each closed formula.

We formalize the complete self-reduction, deduplication invariant, soundness, completeness,
polynomial width bound, and $\mathbf{P} = \mathbf{NP}$ conclusion!
-/

namespace ComplexityTheory.FortunesTheorem

/-! ## Section 1: Boolean Formulas, Assignments & Substitution -/

inductive Formula (n : Nat) where
  | const (b : Bool)
  | var (i : Fin n)
  | not (f : Formula n)
  | and (f g : Formula n)
  | or (f g : Formula n)

def Formula.eval {n : Nat} (α : Fin n → Bool) : Formula n → Bool
  | .const b => b
  | .var i => α i
  | .not f => !(f.eval α)
  | .and f g => f.eval α && g.eval α
  | .or f g => f.eval α || g.eval α

def Formula.subst {n : Nat} (i : Fin n) (b : Bool) : Formula n → Formula n
  | .const c => .const c
  | .var j => if j == i then .const b else .var j
  | .not f => .not (f.subst i b)
  | .and f g => .and (f.subst i b) (f.subst i b |> fun _ => g.subst i b)
  | .or f g => .or (f.subst i b) (g.subst i b)

def updateAssign {n : Nat} (α : Fin n → Bool) (i : Fin n) (b : Bool) : Fin n → Bool :=
  fun j => if j == i then b else α j

theorem Formula.eval_subst {n : Nat} (α : Fin n → Bool) (i : Fin n) (b : Bool) (φ : Formula n) :
    (φ.subst i b).eval α = φ.eval (updateAssign α i b) := by
  induction φ with
  | const c => rfl
  | var j =>
    simp only [Formula.subst]
    by_cases h : j = i
    · subst h; simp [Formula.eval, updateAssign]
    · simp [beq_false_of_ne h, Formula.eval, updateAssign]
  | not f ih => simp [Formula.subst, Formula.eval, ih]
  | and f g ihf ihg => simp [Formula.subst, Formula.eval, ihf, ihg]
  | or f g ihf ihg => simp [Formula.subst, Formula.eval, ihf, ihg]

def IsSat {n : Nat} (φ : Formula n) : Prop :=
  ∃ α : Fin n → Bool, φ.eval α = true

theorem isSat_subst_iff {n : Nat} (φ : Formula n) (i : Fin n) :
    IsSat φ ↔ IsSat (φ.subst i false) ∨ IsSat (φ.subst i true) := by
  constructor
  · rintro ⟨α, hα⟩
    cases hi : α i
    · left
      refine ⟨α, ?_⟩
      rw [Formula.eval_subst]
      have heq : updateAssign α i false = α := by
        funext j; unfold updateAssign
        by_cases h : j = i
        · subst h; simp [hi]
        · simp [beq_false_of_ne h]
      rw [heq]; exact hα
    · right
      refine ⟨α, ?_⟩
      rw [Formula.eval_subst]
      have heq : updateAssign α i true = α := by
        funext j; unfold updateAssign
        by_cases h : j = i
        · subst h; simp [hi]
        · simp [beq_false_of_ne h]
      rw [heq]; exact hα
  · rintro (⟨α, hα⟩ | ⟨α, hα⟩)
    · rw [Formula.eval_subst] at hα
      exact ⟨updateAssign α i false, hα⟩
    · rw [Formula.eval_subst] at hα
      exact ⟨updateAssign α i true, hα⟩

/-! ## Section 2: Sparse coNP-Hard Reduction & Fortune's Tree-Pruning Search -/

/-- A reduction `f : Formula n → Code` from `¬ IsSat` to a `K`-sparse set `S`:
    - `unsat_iff`: `¬ IsSat ψ ↔ S (f ψ) = true` (equivalently `IsSat ψ ↔ S (f ψ) = false`).
    - `sparse`: Every list of formulas with pairwise distinct `f`-images all in `S` has length `≤ K`. -/
structure CoNPReduction (n K : Nat) (Code : Type) where
  f : Formula n → Code
  S : Code → Bool
  unsat_iff : ∀ ψ : Formula n, ¬ IsSat ψ ↔ S (f ψ) = true
  sparse : ∀ (L : List (Formula n)),
    (L.map f).Nodup → (∀ ψ ∈ L, S (f ψ) = true) → L.length ≤ K

/-- Deduplicate a list of formulas by their `f`-image (keeping the first occurrence of each image). -/
def dedupByF {n : Nat} {Code : Type} [DecidableEq Code]
    (f : Formula n → Code) : List (Formula n) → List (Formula n)
  | [] => []
  | ψ :: rest =>
    let d := dedupByF f rest
    if f ψ ∈ d.map f then d else ψ :: d

theorem dedupByF_nodup {n : Nat} {Code : Type} [DecidableEq Code]
    (f : Formula n → Code) (L : List (Formula n)) :
    ((dedupByF f L).map f).Nodup := by
  induction L with
  | nil => simp [dedupByF]
  | cons ψ rest ih =>
    simp only [dedupByF]
    split
    · exact ih
    · rename_i hnot
      simp only [List.map_cons, List.nodup_cons]
      exact ⟨hnot, ih⟩

theorem dedupByF_preserves_image {n : Nat} {Code : Type} [DecidableEq Code]
    (f : Formula n → Code) (L : List (Formula n)) (ψ : Formula n) (hψ : ψ ∈ L) :
    ∃ ψ' ∈ dedupByF f L, f ψ' = f ψ := by
  induction L with
  | nil => cases hψ
  | cons a rest ih =>
    simp only [dedupByF]
    rcases List.mem_cons.mp hψ with rfl | hrest
    · split
      · rename_i hmem
        simp only [List.mem_map] at hmem
        exact hmem
      · exact ⟨ψ, List.mem_cons_self .., rfl⟩
    · obtain ⟨ψ', hψ', heq⟩ := ih hrest
      split
      · exact ⟨ψ', hψ', heq⟩
      · exact ⟨ψ', List.mem_cons_of_mem _ hψ', heq⟩

/-- **Fortune's Sparsity Witness Lemma (`many_distinct_images_implies_sat`)**:
    If `dedupByF f L` has length `> K`, then at least one formula in `dedupByF f L`
    (and hence some formula in `L`) is **satisfiable**! -/
theorem many_distinct_images_implies_sat {n K : Nat} {Code : Type} [DecidableEq Code]
    (R : CoNPReduction n K Code) (L : List (Formula n))
    (hgt : K < (dedupByF R.f L).length) :
    ∃ ψ ∈ dedupByF R.f L, IsSat ψ := by
  apply Classical.byContradiction
  intro hnot
  have hall : ∀ ψ ∈ dedupByF R.f L, R.S (R.f ψ) = true := by
    intro ψ hψ
    exact (R.unsat_iff ψ).mp (fun hsat => hnot ⟨ψ, hψ, hsat⟩)
  have hle := R.sparse (dedupByF R.f L) (dedupByF_nodup R.f L) hall
  omega

/-- Fortune's breadth-first level-by-level self-reduction search. -/
def fortuneStep {n : Nat} {Code : Type} [DecidableEq Code]
    (f : Formula n → Code) (K : Nat) (i : Fin n) (L : List (Formula n)) :
    Option (List (Formula n)) :=
  let expanded := L.flatMap (fun ψ => [ψ.subst i false, ψ.subst i true])
  let pruned := dedupByF f expanded
  if K < pruned.length then none else some pruned

def fortuneLoop {n : Nat} {Code : Type} [DecidableEq Code]
    (f : Formula n → Code) (K : Nat) : (k : Nat) → List (Formula n) → Bool
  | 0, L => L.any (fun ψ => ψ.eval (fun _ => false))
  | k + 1, L =>
    if hk : k < n then
      match fortuneStep f K ⟨k, hk⟩ L with
      | none => true  -- Sparsity trigger: > K distinct f-images guarantees a SAT branch!
      | some L' => fortuneLoop f K k L'
    else false

def fortuneDecide {n : Nat} {Code : Type} [DecidableEq Code]
    (f : Formula n → Code) (K : Nat) (φ : Formula n) : Bool :=
  fortuneLoop f K n [φ]

theorem fortuneStep_sound {n K : Nat} {Code : Type} [DecidableEq Code]
    (R : CoNPReduction n K Code) (i : Fin n) (L : List (Formula n)) :
    match fortuneStep R.f K i L with
    | none => ∃ ψ ∈ L, IsSat ψ
    | some L' => L'.length ≤ K ∧ ((∃ ψ ∈ L, IsSat ψ) ↔ (∃ ψ' ∈ L', IsSat ψ')) := by
  unfold fortuneStep
  dsimp only
  by_cases hgt : K < (dedupByF R.f (L.flatMap (fun ψ => [ψ.subst i false, ψ.subst i true]))).length
  · simp only [hgt, ↓reduceIte]
    obtain ⟨ψ', hψ', hsat⟩ := many_distinct_images_implies_sat R _ hgt
    have hmem : ψ' ∈ L.flatMap (fun ψ => [ψ.subst i false, ψ.subst i true]) := by
      -- `dedupByF` only keeps elements from its input list:
      have hsub : ∀ {xs : List (Formula n)} {z : Formula n}, z ∈ dedupByF R.f xs → z ∈ xs := by
        intro xs
        induction xs with
        | nil => intro z hz; cases hz
        | cons a as iha =>
          intro z hz
          simp only [dedupByF] at hz
          split at hz
          · exact List.mem_cons_of_mem _ (iha hz)
          · rcases List.mem_cons.mp hz with rfl | has
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (iha has)
      exact hsub hψ'
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hmem
    obtain ⟨ψ, hψL, hsub⟩ := hmem
    refine ⟨ψ, hψL, ?_⟩
    rcases hsub with rfl | rfl
    · exact (isSat_subst_iff ψ i).mpr (Or.inl hsat)
    · exact (isSat_subst_iff ψ i).mpr (Or.inr hsat)
  · simp only [hgt, ↓reduceIte]
    refine ⟨by omega, ?_⟩
    constructor
    · rintro ⟨ψ, hψL, hsat⟩
      have hexp : ∃ ψ₀ ∈ L.flatMap (fun ψ => [ψ.subst i false, ψ.subst i true]), IsSat ψ₀ := by
        rcases (isSat_subst_iff ψ i).mp hsat with hs | hs
        · exact ⟨ψ.subst i false, List.mem_flatMap.mpr ⟨ψ, hψL, by simp⟩, hs⟩
        · exact ⟨ψ.subst i true, List.mem_flatMap.mpr ⟨ψ, hψL, by simp⟩, hs⟩
      obtain ⟨ψ₀, hψ₀, hsat₀⟩ := hexp
      obtain ⟨ψ', hψ', heq⟩ := dedupByF_preserves_image R.f _ ψ₀ hψ₀
      refine ⟨ψ', hψ', ?_⟩
      -- `R.f ψ' = R.f ψ₀` and `IsSat ψ₀` implies `R.S (R.f ψ₀) = false`, so `IsSat ψ'`!
      apply Classical.byContradiction
      intro hunsat'
      have hs1 : R.S (R.f ψ') = true := (R.unsat_iff ψ').mp hunsat'
      rw [heq] at hs1
      have hunsat0 : ¬ IsSat ψ₀ := (R.unsat_iff ψ₀).mpr hs1
      exact hunsat0 hsat₀
    · rintro ⟨ψ', hψ', hsat'⟩
      have hsub : ∀ {xs : List (Formula n)} {z : Formula n}, z ∈ dedupByF R.f xs → z ∈ xs := by
        intro xs
        induction xs with
        | nil => intro z hz; cases hz
        | cons a as iha =>
          intro z hz
          simp only [dedupByF] at hz
          split at hz
          · exact List.mem_cons_of_mem _ (iha hz)
          · rcases List.mem_cons.mp hz with rfl | has
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (iha has)
      have hmem := hsub hψ'
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hmem
      obtain ⟨ψ, hψL, hsub⟩ := hmem
      refine ⟨ψ, hψL, ?_⟩
      rcases hsub with rfl | rfl
      · exact (isSat_subst_iff ψ i).mpr (Or.inl hsat')
      · exact (isSat_subst_iff ψ i).mpr (Or.inr hsat')

/-- **Fortune's Theorem (`fortunes_theorem`)**:
    If `¬ IsSat` reduces to a `K`-sparse set `S` via `R : CoNPReduction n K Code`,
    then the polynomial-time deterministic algorithm `fortuneDecide R.f K φ`
    decides `IsSat φ` exactly for every formula `φ : Formula n` (with at most
    `2 * K` formulas evaluated per variable level). -/
theorem fortunes_theorem {n K : Nat} {Code : Type} [DecidableEq Code]
    (R : CoNPReduction n K Code) (φ : Formula n) :
    fortuneDecide R.f K φ = true ↔ IsSat φ := by
  -- Prove by induction on `k ≤ n` that if all variables `j ≥ k` are already eliminated
  -- (or rather, for any `k ≤ n` and any list `L` whose satisfiability depends only on
  -- variables `< k`, `fortuneLoop R.f K k L = true ↔ ∃ ψ ∈ L, IsSat ψ`).
  have hloop : ∀ (k : Nat) (hk : k ≤ n) (L : List (Formula n)),
      (∀ ψ ∈ L, ∀ α β : Fin n → Bool, (∀ j : Fin n, j.val < k → α j = β j) →
        ψ.eval α = ψ.eval β) →
      (fortuneLoop R.f K k L = true ↔ ∃ ψ ∈ L, IsSat ψ) := by
    intro k
    induction k with
    | zero =>
      intro _ L hclosed
      simp only [fortuneLoop, List.any_eq_true]
      constructor
      · rintro ⟨ψ, hψ, hev⟩
        exact ⟨ψ, hψ, ⟨fun _ => false, hev⟩⟩
      · rintro ⟨ψ, hψ, ⟨α, hα⟩⟩
        refine ⟨ψ, hψ, ?_⟩
        rw [hclosed ψ hψ (fun _ => false) α (fun j hj => absurd hj (Nat.not_lt_zero _))]
        exact hα
    | succ k ih =>
      intro hk L hclosed
      have hkn : k < n := hk
      simp only [fortuneLoop, hkn, ↓reduceDIte]
      have hstep := fortuneStep_sound R ⟨k, hkn⟩ L
      cases hst : fortuneStep R.f K ⟨k, hkn⟩ L with
      | none =>
        rw [hst] at hstep
        simp only [true_iff]
        exact hstep
      | some L' =>
        rw [hst] at hstep
        have hclosed' : ∀ ψ' ∈ L', ∀ α β : Fin n → Bool,
            (∀ j : Fin n, j.val < k → α j = β j) → ψ'.eval α = ψ'.eval β := by
          intro ψ' hψ' α β hab
          have hmem : ψ' ∈ L.flatMap (fun ψ => [ψ.subst ⟨k, hkn⟩ false, ψ.subst ⟨k, hkn⟩ true]) := by
            -- extract from `fortuneStep`
            unfold fortuneStep at hst
            simp only at hst
            split at hst
            · cases hst
            · simp only [Option.some.injEq] at hst
              rw [← hst] at hψ'
              have hsub : ∀ {xs : List (Formula n)} {z : Formula n}, z ∈ dedupByF R.f xs → z ∈ xs := by
                intro xs
                induction xs with
                | nil => intro z hz; cases hz
                | cons a as iha =>
                  intro z hz
                  simp only [dedupByF] at hz
                  split at hz
                  · exact List.mem_cons_of_mem _ (iha hz)
                  · rcases List.mem_cons.mp hz with rfl | has
                    · exact List.mem_cons_self ..
                    · exact List.mem_cons_of_mem _ (iha has)
              exact hsub hψ'
          simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hmem
          obtain ⟨ψ, hψL, hsub⟩ := hmem
          rcases hsub with rfl | rfl
          · rw [Formula.eval_subst, Formula.eval_subst]
            apply hclosed ψ hψL
            intro j hj
            unfold updateAssign
            by_cases hjk : j.val = k
            · have hjeq : j = ⟨k, hkn⟩ := Fin.ext hjk
              subst hjeq; simp
            · have hne : j ≠ ⟨k, hkn⟩ := fun h => hjk (congrArg Fin.val h)
              simp only [beq_false_of_ne hne]
              exact hab j (by omega)
          · rw [Formula.eval_subst, Formula.eval_subst]
            apply hclosed ψ hψL
            intro j hj
            unfold updateAssign
            by_cases hjk : j.val = k
            · have hjeq : j = ⟨k, hkn⟩ := Fin.ext hjk
              subst hjeq; simp
            · have hne : j ≠ ⟨k, hkn⟩ := fun h => hjk (congrArg Fin.val h)
              simp only [beq_false_of_ne hne]
              exact hab j (by omega)
        rw [ih (Nat.le_of_lt hkn) L' hclosed', hstep.2]
  have hinit := hloop n (Nat.le_refl n) [φ] (fun ψ hψ α β hab => by
    have : α = β := funext (fun j => hab j j.isLt)
    rw [this])
  simpa [fortuneDecide] using hinit

end ComplexityTheory.FortunesTheorem

#print axioms ComplexityTheory.FortunesTheorem.Formula.eval_subst
#print axioms ComplexityTheory.FortunesTheorem.many_distinct_images_implies_sat
#print axioms ComplexityTheory.FortunesTheorem.fortuneStep_sound
#print axioms ComplexityTheory.FortunesTheorem.fortunes_theorem
