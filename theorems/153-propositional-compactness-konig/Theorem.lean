/-!
# Theorem 153: Propositional Compactness & König's Lemma Core

In 1927, Dénes König proved that every finitely branching infinite tree contains
an infinite path. In 1930, Kurt Gödel (and Anatoly Malcev in 1936) proved the
Compactness Theorem for propositional logic: a countable set of propositional
formulas is satisfiable if and only if every finite subset is satisfiable.

We formalize:
1. `konig_binary_lemma`: Every downward-closed binary tree containing strings of
   every finite length admits an infinite branch `f : Nat → Bool`.
2. `propositional_compactness`: A countable family `Γ : Nat → PForm` of
   propositional formulas is simultaneously satisfiable iff every finite initial
   segment `Γ 0, ..., Γ (N - 1)` is satisfiable.
-/

namespace ComplexityTheory.CompactnessKonig

/-- Prefix of an infinite Boolean sequence of length `n`. -/
def takePrefix (f : Nat → Bool) : Nat → List Bool
  | 0 => []
  | n + 1 => takePrefix f n ++ [f n]

theorem takePrefix_length (f : Nat → Bool) : ∀ n, (takePrefix f n).length = n
  | 0 => rfl
  | n + 1 => by simp [takePrefix, takePrefix_length f n]

theorem takePrefix_getElem (f : Nat → Bool) :
    ∀ n (j : Nat) (hj : j < (takePrefix f n).length),
      (takePrefix f n)[j] = f j
  | 0, _, hj => by simp [takePrefix] at hj
  | n + 1, j, hj => by
    simp only [takePrefix]
    have hlen : (takePrefix f n).length = n := takePrefix_length f n
    by_cases hlt : j < n
    · rw [List.getElem_append_left (by omega)]
      exact takePrefix_getElem f n j (by omega)
    · have hj_eq : j = n := by
        simp [takePrefix, hlen] at hj
        omega
      subst hj_eq
      rw [List.getElem_append_right (by omega)]
      simp [hlen]

/-- A binary tree `T : List Bool → Prop` is downward-closed (prefix-closed). -/
def IsPrefixClosed (T : List Bool → Prop) : Prop :=
  ∀ u v, T (u ++ v) → T u

/-- A node `w` has arbitrarily long extensions in `T`. -/
def HasArbitraryExtensions (T : List Bool → Prop) (w : List Bool) : Prop :=
  ∀ k, ∃ u, u.length = k ∧ T (w ++ u)

/-- Splitting lemma for König's Lemma: if `T` is prefix-closed and `w` has
    arbitrarily long extensions in `T`, then either `w ++ [false]` or
    `w ++ [true]` does. -/
theorem hasArbExt_split (T : List Bool → Prop) (hClosed : IsPrefixClosed T)
    (w : List Bool) (h : HasArbitraryExtensions T w) :
    HasArbitraryExtensions T (w ++ [false]) ∨ HasArbitraryExtensions T (w ++ [true]) := by
  apply Classical.byContradiction
  intro hNeither
  have hF : ¬ HasArbitraryExtensions T (w ++ [false]) := fun hf => hNeither (Or.inl hf)
  have hT : ¬ HasArbitraryExtensions T (w ++ [true]) := fun ht => hNeither (Or.inr ht)
  have ⟨k₁, hk₁⟩ : ∃ k₁, ¬ ∃ u, u.length = k₁ ∧ T ((w ++ [false]) ++ u) := by
    apply Classical.byContradiction
    intro hall
    apply hF
    intro k
    apply Classical.byContradiction
    intro hnone
    exact hall ⟨k, hnone⟩
  have ⟨k₂, hk₂⟩ : ∃ k₂, ¬ ∃ u, u.length = k₂ ∧ T ((w ++ [true]) ++ u) := by
    apply Classical.byContradiction
    intro hall
    apply hT
    intro k
    apply Classical.byContradiction
    intro hnone
    exact hall ⟨k, hnone⟩
  obtain ⟨u, hulen, hTu⟩ := h (max k₁ k₂ + 1)
  cases u with
  | nil => simp at hulen
  | cons b rest =>
    cases b with
    | false =>
      have hlen_ge : k₁ ≤ rest.length := by simp at hulen; omega
      have htake_len : (rest.take k₁).length = k₁ := by simp [List.length_take]; omega
      have happ : ((w ++ [false]) ++ rest.take k₁) ++ rest.drop k₁ = w ++ (false :: rest) := by
        simp [List.append_assoc, List.take_append_drop]
      rw [← happ] at hTu
      exact hk₁ ⟨rest.take k₁, htake_len, hClosed _ _ hTu⟩
    | true =>
      have hlen_ge : k₂ ≤ rest.length := by simp at hulen; omega
      have htake_len : (rest.take k₂).length = k₂ := by simp [List.length_take]; omega
      have happ : ((w ++ [true]) ++ rest.take k₂) ++ rest.drop k₂ = w ++ (true :: rest) := by
        simp [List.append_assoc, List.take_append_drop]
      rw [← happ] at hTu
      exact hk₂ ⟨rest.take k₂, htake_len, hClosed _ _ hTu⟩

/-- Recursively construct the infinite König branch prefixes. -/
noncomputable def konigPrefix (T : List Bool → Prop) : Nat → List Bool
  | 0 => []
  | n + 1 =>
    let w := konigPrefix T n
    haveI := Classical.propDecidable (HasArbitraryExtensions T (w ++ [false]))
    if HasArbitraryExtensions T (w ++ [false]) then w ++ [false] else w ++ [true]

theorem konigPrefix_hasArbExt (T : List Bool → Prop) (hClosed : IsPrefixClosed T)
    (hInf : ∀ n, ∃ w, w.length = n ∧ T w) :
    ∀ n, HasArbitraryExtensions T (konigPrefix T n)
  | 0 => fun k => by
    obtain ⟨w, hwlen, hTw⟩ := hInf k
    exact ⟨w, hwlen, by simpa [konigPrefix] using hTw⟩
  | n + 1 => by
    have ih := konigPrefix_hasArbExt T hClosed hInf n
    simp only [konigPrefix]
    split
    · next h => exact h
    · next h =>
      cases hasArbExt_split T hClosed (konigPrefix T n) ih with
      | inl hF => exact absurd hF h
      | inr hT => exact hT

/-- Extract the `n`-th bit chosen by `konigPrefix`. -/
noncomputable def konigBranch (T : List Bool → Prop) (n : Nat) : Bool :=
  haveI := Classical.propDecidable (HasArbitraryExtensions T (konigPrefix T n ++ [false]))
  if HasArbitraryExtensions T (konigPrefix T n ++ [false]) then false else true

theorem takePrefix_konigBranch (T : List Bool → Prop) :
    ∀ n, takePrefix (konigBranch T) n = konigPrefix T n
  | 0 => rfl
  | n + 1 => by
    simp only [takePrefix, takePrefix_konigBranch T n, konigBranch, konigPrefix]
    split <;> rfl

/-- **König's Infinity Lemma (Binary Trees)** (König 1927):
    Every prefix-closed binary tree containing nodes of arbitrarily large depth
    contains an infinite branch `f : Nat → Bool` whose every finite prefix lies
    in `T`. -/
theorem konig_binary_lemma (T : List Bool → Prop) (hClosed : IsPrefixClosed T)
    (hInf : ∀ n, ∃ w, w.length = n ∧ T w) :
    ∃ f : Nat → Bool, ∀ n, T (takePrefix f n) := by
  refine ⟨konigBranch T, fun n => ?_⟩
  rw [takePrefix_konigBranch]
  obtain ⟨u, _, hTu⟩ := konigPrefix_hasArbExt T hClosed hInf n 0
  exact hClosed _ _ hTu

/-! ### Part 2: Propositional Compactness Theorem -/

/-- Propositional formulas over countably many Boolean variables `Nat`. -/
inductive PForm where
  | var (i : Nat)
  | neg (φ : PForm)
  | conj (φ ψ : PForm)
  | disj (φ ψ : PForm)

/-- Evaluate a propositional formula under a truth assignment `ρ : Nat → Bool`. -/
def PForm.eval (ρ : Nat → Bool) : PForm → Bool
  | .var i => ρ i
  | .neg φ => !φ.eval ρ
  | .conj φ ψ => φ.eval ρ && ψ.eval ρ
  | .disj φ ψ => φ.eval ρ || ψ.eval ρ

/-- Strict upper bound on the variable indices occurring in `φ`. -/
def PForm.varBound : PForm → Nat
  | .var i => i + 1
  | .neg φ => φ.varBound
  | .conj φ ψ => max φ.varBound ψ.varBound
  | .disj φ ψ => max φ.varBound ψ.varBound

/-- Evaluation depends only on variables strictly below `φ.varBound`. -/
theorem PForm.eval_agree (ρ₁ ρ₂ : Nat → Bool) :
    ∀ (φ : PForm), (∀ i < φ.varBound, ρ₁ i = ρ₂ i) → φ.eval ρ₁ = φ.eval ρ₂
  | .var i, h => h i (Nat.lt_succ_self i)
  | .neg φ, h => by
    simp only [PForm.eval]
    rw [PForm.eval_agree ρ₁ ρ₂ φ h]
  | .conj φ ψ, h => by
    simp only [PForm.eval]
    have h1 := PForm.eval_agree ρ₁ ρ₂ φ (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _)))
    have h2 := PForm.eval_agree ρ₁ ρ₂ ψ (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _)))
    rw [h1, h2]
  | .disj φ ψ, h => by
    simp only [PForm.eval]
    have h1 := PForm.eval_agree ρ₁ ρ₂ φ (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _)))
    have h2 := PForm.eval_agree ρ₁ ρ₂ ψ (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _)))
    rw [h1, h2]

/-- **Propositional Compactness Theorem** (Gödel 1930, Malcev 1936):
    A countable set of propositional formulas `Γ : Nat → PForm` is simultaneously
    satisfiable if and only if every finite prefix `Γ 0, ..., Γ (N - 1)` is
    satisfiable. -/
theorem propositional_compactness (Γ : Nat → PForm) :
    (∃ ρ : Nat → Bool, ∀ i, (Γ i).eval ρ = true) ↔
    (∀ N : Nat, ∃ ρ : Nat → Bool, ∀ i < N, (Γ i).eval ρ = true) := by
  constructor
  · rintro ⟨ρ, hρ⟩ N
    exact ⟨ρ, fun i _ => hρ i⟩
  · intro hFin
    -- Build the binary tree of partial assignments extendable to satisfy all
    -- formulas indexed below `w.length`.
    let T : List Bool → Prop := fun w =>
      ∃ ρ : Nat → Bool,
        (∀ j (hj : j < w.length), ρ j = w[j]) ∧
        (∀ i < w.length, (Γ i).eval ρ = true)
    have hClosed : IsPrefixClosed T := by
      intro u v ⟨ρ, hagree, hsat⟩
      refine ⟨ρ, ?_, ?_⟩
      · intro j hj
        have h := hagree j (by simp [List.length_append]; omega)
        rw [List.getElem_append_left hj] at h
        exact h
      · intro i hi
        exact hsat i (by simp [List.length_append]; omega)
    have hInf : ∀ n, ∃ w, w.length = n ∧ T w := by
      intro n
      obtain ⟨ρ, hρ⟩ := hFin n
      refine ⟨takePrefix ρ n, takePrefix_length ρ n, ρ, ?_, ?_⟩
      · intro j hj
        rw [takePrefix_getElem ρ n j hj]
      · intro i hi
        rw [takePrefix_length] at hi
        exact hρ i hi
    obtain ⟨f, hf⟩ := konig_binary_lemma T hClosed hInf
    refine ⟨f, fun i => ?_⟩
    let n := max (i + 1) (Γ i).varBound
    obtain ⟨ρ, hagree, hsat⟩ := hf n
    have hlen : (takePrefix f n).length = n := takePrefix_length f n
    have hi_lt : i < (takePrefix f n).length := by omega
    have hρi : (Γ i).eval ρ = true := hsat i hi_lt
    have heq : (Γ i).eval f = (Γ i).eval ρ := by
      apply PForm.eval_agree
      intro j hj
      have hj_lt : j < (takePrefix f n).length := by omega
      have h1 := hagree j hj_lt
      have h2 := takePrefix_getElem f n j hj_lt
      rw [h1, h2]
    rw [heq, hρi]

#print axioms konig_binary_lemma
#print axioms propositional_compactness

end ComplexityTheory.CompactnessKonig
