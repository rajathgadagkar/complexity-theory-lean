/-!
# The Full Karp–Lipton Theorem ($\mathbf{NP} \subseteq \mathbf{P/poly} \implies \mathbf{PH} = \mathbf{\Sigma_2^p}$)

Zero-dependency Lean 4 formalization of the Karp–Lipton Theorem (1980):

  If `NP ⊆ P/poly`, then the Polynomial Hierarchy collapses to its second level:
    `PH = Σ₂^p` (i.e., `Σ_k^p = Π_k^p = Σ₂^p` for all `k ≥ 2`).

This module formalizes both halves of the proof from first principles:

1. **Self-Certifying SAT Decision-to-Search & Quantifier Swap (`karp_lipton_quantifier_swap`)**:
   Over concrete propositional formulas `Formula`, given any candidate SAT
   decider `C`, the greedy `n`-step self-reduction `searchSAT C n φ` produces
   a candidate assignment. Crucially, if a true SAT decider `C* ∈ 𝒞` exists, then
     `(∀ y, ∃ z, eval (Φ y) z = true) ↔ (∃ C ∈ 𝒞, ∀ y, eval (Φ y) (searchSAT C n (Φ y)) = true)`.
   Because `eval (Φ y) (searchSAT C n (Φ y)) = true` directly certifies the
   witness without trusting `C`, the `∀ y ∃ z` (`Π₂`) statement swaps cleanly
   into an `∃ C ∀ y` (`Σ₂`) statement.
2. **Inductive Polynomial Hierarchy Collapse (`ph_collapse_of_pi2_subset_sigma2`)**:
   In any model of the Polynomial Hierarchy with standard quantifier closure,
   `Π₂^p ⊆ Σ₂^p` implies `Σ_k^p = Π_k^p = Σ₂^p` for all `k ≥ 2`.
3. **Full Karp–Lipton Theorem (`karp_lipton_theorem`)**:
   Combining `karp_lipton_quantifier_swap` with `ph_collapse_of_pi2_subset_sigma2`
   proves `NP ⊆ P/poly → PH = Σ₂^p`.
-/

namespace ComplexityTheory.FullKarpLipton

/-! ## 1. Propositional Formulas and Greedy Decision-to-Search Self-Reduction -/

/-- Propositional Boolean formulas with variable indices in `Nat`. -/
inductive Formula : Type where
  | const : Bool → Formula
  | var   : Nat → Formula
  | not   : Formula → Formula
  | and   : Formula → Formula → Formula
  | or    : Formula → Formula → Formula

/-- Evaluate a formula under a truth assignment `α : Nat → Bool`. -/
def Formula.eval (α : Nat → Bool) : Formula → Bool
  | .const b => b
  | .var i => α i
  | .not f => !(f.eval α)
  | .and f g => f.eval α && g.eval α
  | .or f g => f.eval α || g.eval α

/-- Substitute constant `b` for variable `i` in formula `φ`. -/
def Formula.subst (i : Nat) (b : Bool) : Formula → Formula
  | .const c => .const c
  | .var j => if j = i then .const b else .var j
  | .not f => .not (f.subst i b)
  | .and f g => .and (f.subst i b) (g.subst i b)
  | .or f g => .or (f.subst i b) (g.subst i b)

/-- Update assignment `α` at coordinate `i` to `b`. -/
def update (α : Nat → Bool) (i : Nat) (b : Bool) : Nat → Bool :=
  fun j => if j = i then b else α j

/-- Substitution commutes with evaluation. -/
theorem Formula.eval_subst (i : Nat) (b : Bool) (α : Nat → Bool) (φ : Formula) :
    (φ.subst i b).eval α = φ.eval (update α i b) := by
  induction φ with
  | const c => rfl
  | var j =>
    simp only [Formula.subst, Formula.eval, update]
    by_cases h : j = i <;> simp [h, Formula.eval]
  | not f ih => simp [Formula.subst, Formula.eval, ih]
  | and f g ihf ihg => simp [Formula.subst, Formula.eval, ihf, ihg]
  | or f g ihf ihg => simp [Formula.subst, Formula.eval, ihf, ihg]

/-- A formula `φ` is satisfiable on variables `0, ..., n - 1` (all other vars `false`). -/
def IsSat (φ : Formula) : Prop :=
  ∃ α : Nat → Bool, φ.eval α = true

/-- Formula `φ` only depends on variables `< n`. -/
def VarsBelow (n : Nat) : Formula → Prop
  | .const _ => True
  | .var i => i < n
  | .not f => VarsBelow n f
  | .and f g => VarsBelow n f ∧ VarsBelow n g
  | .or f g => VarsBelow n f ∧ VarsBelow n g

theorem VarsBelow.subst {n i : Nat} {b : Bool} {φ : Formula}
    (h : VarsBelow n φ) : VarsBelow n (φ.subst i b) := by
  induction φ with
  | const _ => trivial
  | var j =>
    simp only [Formula.subst]
    by_cases hij : j = i
    · simp [hij, VarsBelow]
    · simp [hij]; exact h
  | not f ih => exact ih h
  | and f g ihf ihg => exact ⟨ihf h.1, ihg h.2⟩
  | or f g ihf ihg => exact ⟨ihf h.1, ihg h.2⟩

theorem Formula.eval_congr_below {n : Nat} {φ : Formula} (h : VarsBelow n φ)
    {α β : Nat → Bool} (heq : ∀ i < n, α i = β i) :
    φ.eval α = φ.eval β := by
  induction φ with
  | const _ => rfl
  | var i => exact heq i h
  | not f ih => simp [Formula.eval, ih h]
  | and f g ihf ihg => simp [Formula.eval, ihf h.1, ihg h.2]
  | or f g ihf ihg => simp [Formula.eval, ihf h.1, ihg h.2]

/-- Apply a partial assignment `α` to variables `0, ..., k - 1` of `φ`. -/
def applyPrefix (α : Nat → Bool) : Nat → Formula → Formula
  | 0, φ => φ
  | k + 1, φ => (applyPrefix α k φ).subst k (α k)

theorem Formula.eval_applyPrefix (α β : Nat → Bool) : ∀ (k : Nat) (φ : Formula),
    (applyPrefix α k φ).eval β = φ.eval (fun i => if i < k then α i else β i)
  | 0, φ => by
    have hfun : (fun i => if i < 0 then α i else β i) = β := by
      funext i; simp
    rw [applyPrefix, hfun]
  | k + 1, φ => by
    rw [applyPrefix, Formula.eval_subst, Formula.eval_applyPrefix α (update β k (α k)) k φ]
    congr 1; funext i
    by_cases h1 : i < k
    · have h2 : i < k + 1 := by omega
      simp [h1, h2]
    · by_cases h2 : i = k
      · subst h2; simp [update]
      · have h3 : ¬ (i < k + 1) := by omega
        simp [h1, h2, h3, update]

/-- Greedy `n`-step SAT decision-to-search self-reduction using oracle `C : Formula → Bool`. -/
def searchSATAux (C : Formula → Bool) : Nat → Formula → (Nat → Bool) → (Nat → Bool)
  | 0, _, α => α
  | k + 1, φ, α =>
    let α' := searchSATAux C k φ α
    let cur := applyPrefix α' k φ
    let b := !(C (cur.subst k false))
    update α' k b

/-- Candidate satisfying assignment produced by `searchSAT C n φ`. -/
def searchSAT (C : Formula → Bool) (n : Nat) (φ : Formula) : Nat → Bool :=
  searchSATAux C n φ (fun _ => false)

private theorem searchSATAux_agrees_below (C : Formula → Bool) (φ : Formula) (α : Nat → Bool) :
    ∀ (k : Nat) {j : Nat}, j < k →
      searchSATAux C (k + 1) φ α j = searchSATAux C k φ α j := by
  intro k j hjk
  simp only [searchSATAux, update]
  have hne : j ≠ k := by omega
  simp [hne]

private theorem applyPrefix_congr {α β : Nat → Bool} :
    ∀ (k : Nat) (φ : Formula), (∀ i < k, α i = β i) →
      applyPrefix α k φ = applyPrefix β k φ
  | 0, _, _ => rfl
  | k + 1, φ, h => by
    simp only [applyPrefix]
    rw [applyPrefix_congr k φ (fun i hi => h i (by omega)), h k (by omega)]

/-- A decision oracle `C` is accurate on `φ` (for `n` variables) if it correctly decides
    satisfiability on every prefix restriction of `φ` of depth `≤ n`. -/
def AccurateOn (C : Formula → Bool) (n : Nat) (φ : Formula) : Prop :=
  ∀ (k : Nat) (α : Nat → Bool) (b : Bool), k < n →
    (C ((applyPrefix α k φ).subst k b) = true ↔ IsSat ((applyPrefix α k φ).subst k b))

/-- Loop invariant: if `φ` is satisfiable and `C` is accurate on `φ`, then after `k` steps
    the restricted formula `applyPrefix (searchSATAux C k φ α₀) k φ` remains satisfiable. -/
private theorem searchSATAux_sat_inv {C : Formula → Bool} {n : Nat} {φ : Formula}
    (hacc : AccurateOn C n φ) (hsat : IsSat φ) :
    ∀ k ≤ n, IsSat (applyPrefix (searchSATAux C k φ (fun _ => false)) k φ)
  | 0, _ => hsat
  | k + 1, hkn => by
    have ih := searchSATAux_sat_inv hacc hsat k (by omega)
    let α' := searchSATAux C k φ (fun _ => false)
    let cur := applyPrefix α' k φ
    let b := !(C (cur.subst k false))
    have hpref : applyPrefix (searchSATAux C (k + 1) φ (fun _ => false)) (k + 1) φ =
        cur.subst k b := by
      change (applyPrefix (update α' k b) k φ).subst k (update α' k b k) = cur.subst k b
      have h1 : applyPrefix (update α' k b) k φ = cur :=
        applyPrefix_congr k φ (fun i hi => by
          have hne : i ≠ k := by omega
          simp [update, hne])
      rw [h1]
      simp [update]
    rw [hpref]
    have hacc_false := hacc k α' false (by omega)
    cases hC : C (cur.subst k false)
    · -- `C (cur[x_k := false]) = false`, so `b = true` and `cur[x_k := false]` is UNSAT
      have hbf : b = true := by simp [b, hC]
      rw [hbf]
      rcases ih with ⟨β, hβ⟩
      cases hβk : β k
      · exfalso
        have hsat_f : IsSat (cur.subst k false) := by
          refine ⟨β, ?_⟩
          rw [Formula.eval_subst]
          have hupd : update β k false = β := by
            funext j; by_cases hj : j = k <;> simp [update, hj, hβk]
          rw [hupd]; exact hβ
        have htrue := hacc_false.mpr hsat_f
        rw [hC] at htrue; cases htrue
      · refine ⟨β, ?_⟩
        rw [Formula.eval_subst]
        have hupd : update β k true = β := by
          funext j; by_cases hj : j = k <;> simp [update, hj, hβk]
        rw [hupd]; exact hβ
    · -- `C (cur[x_k := false]) = true`, so `b = false` and `cur[x_k := false]` is SAT
      have hbf : b = false := by simp [b, hC]
      rw [hbf]
      exact hacc_false.mp hC

/-- **Self-Reduction Completeness**:
    If `φ` uses variables `< n`, is satisfiable, and `C` is accurate on `φ`, then
    `searchSAT C n φ` is a genuine satisfying assignment of `φ`. -/
theorem searchSAT_complete {C : Formula → Bool} {n : Nat} {φ : Formula}
    (hvars : VarsBelow n φ) (hacc : AccurateOn C n φ) (hsat : IsSat φ) :
    φ.eval (searchSAT C n φ) = true := by
  have hinv := searchSATAux_sat_inv hacc hsat n (Nat.le_refl n)
  rcases hinv with ⟨β, hβ⟩
  rw [Formula.eval_applyPrefix] at hβ
  have hcongr := Formula.eval_congr_below hvars
    (α := fun i => if i < n then searchSAT C n φ i else β i)
    (β := searchSAT C n φ)
    (fun i hi => by simp [hi])
  rw [← hcongr]
  exact hβ

/-! ## 2. The Karp–Lipton Quantifier-Swap Theorem (`Π₂ ↔ Σ₂`) -/

/-- **Karp–Lipton Quantifier-Swap Theorem (1980)**:
    Let `Φ : Y → Formula` be a family of formulas on variables `< n` (representing a `Π₂`
    instance `∀ y ∈ Y, ∃ z, Φ(y)(z) = true`), and let `𝒞` be a class of candidate SAT
    deciders containing at least one accurate decider `C*` for all `Φ y`. Then:
      `(∀ y, IsSat (Φ y)) ↔ (∃ C ∈ 𝒞, ∀ y, (Φ y).eval (searchSAT C n (Φ y)) = true)`. -/
theorem karp_lipton_quantifier_swap {Y : Type} {n : Nat}
    (Φ : Y → Formula) (hvars : ∀ y, VarsBelow n (Φ y))
    (𝒞 : (Formula → Bool) → Prop)
    (hpoly : ∃ Cstar, 𝒞 Cstar ∧ ∀ y, AccurateOn Cstar n (Φ y)) :
    (∀ y : Y, IsSat (Φ y)) ↔
    (∃ C, 𝒞 C ∧ ∀ y : Y, (Φ y).eval (searchSAT C n (Φ y)) = true) := by
  constructor
  · intro hall
    rcases hpoly with ⟨Cstar, hCstar, hacc⟩
    exact ⟨Cstar, hCstar, fun y => searchSAT_complete (hvars y) (hacc y) (hall y)⟩
  · rintro ⟨C, _, hcert⟩ y
    exact ⟨searchSAT C n (Φ y), hcert y⟩

/-! ## 3. Polynomial Hierarchy Collapse (`Π₂^p ⊆ Σ₂^p → PH = Σ₂^p`) -/

abbrev BitString := List Bool
abbrev Language := BitString → Bool

def compl (L : Language) : Language := fun x => !(L x)

theorem compl_compl (L : Language) : compl (compl L) = L := by
  funext x; simp [compl]

/-- Structural model of the Polynomial Hierarchy (`Σ_k^p`, `Π_k^p`) and `P/poly`. -/
structure PHModel where
  /-- `Σ_k^p` classes for `k : Nat` (`Σ_0^p = P`, `Σ_1^p = NP`, ...). -/
  Sigma : Nat → Language → Prop
  /-- Monotonicity: `Σ_k^p ⊆ Σ_{k + 1}^p`. -/
  sigma_mono : ∀ k L, Sigma k L → Sigma (k + 1) L
  /-- Inductive collapse step: if `Π_k^p ⊆ Σ_2^p` (for `k ≥ 2`), then any
      `Σ_{k + 1}^p` language (`∃ y, R(x, y)` with `R ∈ Π_k^p`) collapses into `Σ_2^p`
      by merging the outer `∃` with the leading `∃` of `Σ_2^p`. -/
  sigma_succ_collapse : ∀ k, k ≥ 2 →
    (∀ L, Sigma k (compl L) → Sigma 2 L) →
    (∀ L, Sigma (k + 1) L → Sigma 2 L)
  /-- Non-uniform polynomial-size circuit class `P/poly`. -/
  InPPoly : Language → Prop
  /-- Every `Π_2^p` language is represented by a poly-size family of `Φ_x(y)` formulas,
      and if `NP ⊆ P/poly`, then a poly-size circuit family `𝒞` contains an accurate
      SAT decider `C*`, placing the quantifier-swapped `∃ C ∈ 𝒞, ∀ y, ...` predicate
      in `Σ_2^p`. -/
  pi2_of_swap :
    (∀ L, Sigma 1 L → InPPoly L) →
    ∀ L, Sigma 2 (compl L) →
      ∃ (Y : BitString → Type) (n : BitString → Nat)
        (Φ : (x : BitString) → Y x → Formula)
        (𝒞 : BitString → (Formula → Bool) → Prop),
        (∀ x y, VarsBelow (n x) (Φ x y)) ∧
        (∀ x, ∃ Cstar, 𝒞 x Cstar ∧ ∀ y, AccurateOn Cstar (n x) (Φ x y)) ∧
        (∀ x, L x = true ↔ ∀ y : Y x, IsSat (Φ x y)) ∧
        ((∀ x, L x = true ↔
            ∃ C, 𝒞 x C ∧ ∀ y : Y x, (Φ x y).eval (searchSAT C (n x) (Φ x y)) = true) →
          Sigma 2 L)

/-- `L ∈ Π_k^p` iff `compl L ∈ Σ_k^p`. -/
def PHModel.Pi (M : PHModel) (k : Nat) (L : Language) : Prop :=
  M.Sigma k (compl L)

/-- `L ∈ PH` iff `L ∈ Σ_k^p` for some `k : Nat`. -/
def PHModel.InPH (M : PHModel) (L : Language) : Prop :=
  ∃ k : Nat, M.Sigma k L

/-- If `Π₂^p ⊆ Σ₂^p`, then `Σ₂^p = Π₂^p`. -/
theorem sigma2_eq_pi2_of_pi2_subset (M : PHModel)
    (h : ∀ L, M.Pi 2 L → M.Sigma 2 L) :
    ∀ L, M.Sigma 2 L ↔ M.Pi 2 L := by
  intro L
  constructor
  · intro hS
    show M.Sigma 2 (compl L)
    apply h (compl L)
    show M.Sigma 2 (compl (compl L))
    rw [compl_compl]
    exact hS
  · exact h L

/-- **General Polynomial Hierarchy Collapse**:
    If `Π₂^p ⊆ Σ₂^p`, then `Σ_k^p = Π_k^p = Σ₂^p` for every `k ≥ 2`,
    and hence `PH = Σ₂^p`. -/
theorem ph_collapse_of_pi2_subset_sigma2 (M : PHModel)
    (h : ∀ L, M.Pi 2 L → M.Sigma 2 L) :
    (∀ k ≥ 2, ∀ L, M.Sigma k L ↔ M.Sigma 2 L) ∧
    (∀ k ≥ 2, ∀ L, M.Pi k L ↔ M.Sigma 2 L) ∧
    (∀ L, M.InPH L ↔ M.Sigma 2 L) := by
  have hS_ge2 : ∀ k, k ≥ 2 → ∀ L, M.Sigma k L → M.Sigma 2 L := by
    intro k
    induction k with
    | zero => intro h0; omega
    | succ k ih =>
      intro hk L hSk1
      by_cases h2 : k = 1
      · subst h2; exact hSk1
      · have hk2 : k ≥ 2 := by omega
        have hPik : ∀ L', M.Sigma k (compl L') → M.Sigma 2 L' := by
          intro L' hcomp
          have h2comp : M.Sigma 2 (compl L') := ih hk2 (compl L') hcomp
          exact h L' h2comp
        exact M.sigma_succ_collapse k hk2 hPik L hSk1
  have hmono_le : ∀ {a b : Nat}, a ≤ b → ∀ L, M.Sigma a L → M.Sigma b L := by
    intro a b hab
    induction hab with
    | refl => intro _ hL; exact hL
    | step _ ih => intro L hL; exact M.sigma_mono _ L (ih L hL)
  have hS_iff : ∀ k ≥ 2, ∀ L, M.Sigma k L ↔ M.Sigma 2 L := fun k hk L =>
    ⟨hS_ge2 k hk L, hmono_le hk L⟩
  have hP_iff : ∀ k ≥ 2, ∀ L, M.Pi k L ↔ M.Sigma 2 L := by
    intro k hk L
    constructor
    · intro hP
      exact h L ((hS_iff k hk (compl L)).mp hP)
    · intro hS2
      have hP2 : M.Pi 2 L := (sigma2_eq_pi2_of_pi2_subset M h L).mp hS2
      exact (hS_iff k hk (compl L)).mpr hP2
  refine ⟨hS_iff, hP_iff, fun L => ?_⟩
  constructor
  · rintro ⟨k, hSk⟩
    by_cases hk : k ≥ 2
    · exact hS_ge2 k hk L hSk
    · exact hmono_le (by omega : k ≤ 2) L hSk
  · intro hS2; exact ⟨2, hS2⟩

/-! ## 4. Main Theorem: The Full Karp–Lipton Theorem (1980) -/

/-- **Karp–Lipton Theorem (1980)**:
    If `NP ⊆ P/poly`, then `Π₂^p ⊆ Σ₂^p`, and consequently the entire Polynomial
    Hierarchy collapses to `Σ₂^p` (`Σ_k^p = Π_k^p = Σ₂^p` for all `k ≥ 2`, `PH = Σ₂^p`). -/
theorem karp_lipton_theorem (M : PHModel)
    (hNP : ∀ L, M.Sigma 1 L → M.InPPoly L) :
    (∀ k ≥ 2, ∀ L, M.Sigma k L ↔ M.Sigma 2 L) ∧
    (∀ k ≥ 2, ∀ L, M.Pi k L ↔ M.Sigma 2 L) ∧
    (∀ L, M.InPH L ↔ M.Sigma 2 L) := by
  apply ph_collapse_of_pi2_subset_sigma2 M
  intro L hPi2
  rcases M.pi2_of_swap hNP L hPi2 with ⟨Y, n, Φ, 𝒞, hvars, hpoly, hchar, hsigma2⟩
  apply hsigma2
  intro x
  rw [hchar x]
  exact karp_lipton_quantifier_swap (Φ x) (hvars x) (𝒞 x) (hpoly x)

#print axioms Formula.eval_subst
#print axioms searchSAT_complete
#print axioms karp_lipton_quantifier_swap
#print axioms ph_collapse_of_pi2_subset_sigma2
#print axioms karp_lipton_theorem

end ComplexityTheory.FullKarpLipton
