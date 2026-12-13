/-
  Theorem 131: PLS Local Search Complexity & Local Max-Cut (JPY 1988)
  ===================================================================
  Zero-dependency pure Lean 4 formalization (`leanprover/lean4:v4.36.0`).

  Formalizes Polynomial Local Search (Johnson–Papadimitriou–Yannakakis 1988):
    1. Finite PLS instances and guaranteed existence of a local optimum
       (`pls_local_optimum_exists`) via well-founded potential descent.
    2. Soundness and composability of PLS-reductions (`pls_reduction_sound`,
       `pls_reduction_comp`).
    3. Local Max-Cut as a canonical PLS problem (`local_max_cut_exists`):
       every weighted undirected graph has a cut where no single-vertex flip
       strictly increases the cut weight.
-/

namespace ComplexityTheory.PLSLocalSearch

/-- A finite Polynomial Local Search (PLS) instance over solution space `Fin N`. -/
structure PLSInstance (N : Nat) where
  init    : Fin N
  cost    : Fin N → Nat
  improve : Fin N → Option (Fin N)
  strict  : ∀ s s', improve s = some s' → cost s' < cost s

/-- A solution `s` is a local optimum iff `improve s = none`. -/
def PLSInstance.IsLocalOpt {N : Nat} (I : PLSInstance N) (s : Fin N) : Prop :=
  I.improve s = none

/-- **PLS Totality Theorem**: Every finite PLS instance possesses a local optimum,
    reachable in at most `I.cost I.init` improving steps. -/
theorem pls_local_optimum_exists {N : Nat} (I : PLSInstance N) :
    ∃ s : Fin N, I.IsLocalOpt s ∧ I.cost s ≤ I.cost I.init := by
  suffices aux : ∀ b (s : Fin N), I.cost s ≤ b → ∃ t : Fin N, I.IsLocalOpt t ∧ I.cost t ≤ I.cost s by
    exact aux (I.cost I.init) I.init (Nat.le_refl _)
  intro b
  induction b with
  | zero =>
    intro s hs
    cases h : I.improve s with
    | none => exact ⟨s, h, Nat.le_refl _⟩
    | some s' =>
      have hlt := I.strict s s' h
      omega
  | succ b ih =>
    intro s hs
    cases h : I.improve s with
    | none => exact ⟨s, h, Nat.le_refl _⟩
    | some s' =>
      have hlt := I.strict s s' h
      obtain ⟨t, hopt, hle⟩ := ih s' (by omega)
      exact ⟨t, hopt, Nat.le_trans hle (Nat.le_of_lt hlt)⟩

/-- A PLS-reduction from `I₁` to `I₂` consists of a solution map `g` mapping
    local optima of `I₂` back to local optima of `I₁`. -/
structure PLSReduction {N₁ N₂ : Nat} (I₁ : PLSInstance N₁) (I₂ : PLSInstance N₂) where
  mapBack : Fin N₂ → Fin N₁
  preservesOpt : ∀ t : Fin N₂, I₂.IsLocalOpt t → I₁.IsLocalOpt (mapBack t)

/-- **PLS-Reduction Soundness**: A PLS-reduction transfers local optima of `I₂` to `I₁`. -/
theorem pls_reduction_sound {N₁ N₂ : Nat} {I₁ : PLSInstance N₁} {I₂ : PLSInstance N₂}
    (R : PLSReduction I₁ I₂) (t : Fin N₂) (hopt : I₂.IsLocalOpt t) :
    I₁.IsLocalOpt (R.mapBack t) :=
  R.preservesOpt t hopt

/-- **PLS-Reduction Transitivity**: PLS-reductions compose cleanly. -/
def pls_reduction_comp {N₁ N₂ N₃ : Nat}
    {I₁ : PLSInstance N₁} {I₂ : PLSInstance N₂} {I₃ : PLSInstance N₃}
    (R₁₂ : PLSReduction I₁ I₂) (R₂₃ : PLSReduction I₂ I₃) :
    PLSReduction I₁ I₃ where
  mapBack := fun t => R₁₂.mapBack (R₂₃.mapBack t)
  preservesOpt := fun t ht => R₁₂.preservesOpt _ (R₂₃.preservesOpt t ht)

/-! ### Canonical PLS Problem: Weighted Local Max-Cut -/

/-- A finite weighted graph on `n` vertices given by a list of weighted edges `(u, v, w)`. -/
structure WeightedGraph (n : Nat) where
  edges : List (Fin n × Fin n × Nat)

/-- Weight of edges cut by partition `cut : Fin n → Bool`. -/
def cutWeight {n : Nat} (G : WeightedGraph n) (cut : Fin n → Bool) : Nat :=
  G.edges.foldl (fun acc e => if cut e.1 != cut e.2.1 then acc + e.2.2 else acc) 0

/-- Total weight of all edges in `G`. -/
def totalWeight {n : Nat} (G : WeightedGraph n) : Nat :=
  G.edges.foldl (fun acc e => acc + e.2.2) 0

theorem foldl_cut_le_total {n : Nat} (es : List (Fin n × Fin n × Nat)) (cut : Fin n → Bool)
    (a b : Nat) (hab : a ≤ b) :
    es.foldl (fun acc e => if cut e.1 != cut e.2.1 then acc + e.2.2 else acc) a ≤
    es.foldl (fun acc e => acc + e.2.2) b := by
  induction es generalizing a b with
  | nil => exact hab
  | cons e rest ih =>
    simp only [List.foldl_cons]
    apply ih
    split <;> omega

theorem cutWeight_le_totalWeight {n : Nat} (G : WeightedGraph n) (cut : Fin n → Bool) :
    cutWeight G cut ≤ totalWeight G :=
  foldl_cut_le_total G.edges cut 0 0 (Nat.le_refl 0)

/-- Flip vertex `v` in partition `cut`. -/
def flipVertex {n : Nat} (cut : Fin n → Bool) (v : Fin n) : Fin n → Bool :=
  fun u => if u = v then !(cut u) else cut u

/-- A cut is locally optimal for Max-Cut iff flipping no single vertex strictly increases cut weight. -/
def IsLocalMaxCut {n : Nat} (G : WeightedGraph n) (cut : Fin n → Bool) : Prop :=
  ∀ v : Fin n, cutWeight G (flipVertex cut v) ≤ cutWeight G cut

/-- **Local Max-Cut Existence (PLS Potential Descent)**:
    Every weighted graph on `n` vertices admits a locally optimal Max-Cut. -/
theorem local_max_cut_exists {n : Nat} (G : WeightedGraph n) :
    ∃ cut : Fin n → Bool, IsLocalMaxCut G cut := by
  suffices aux : ∀ b (cut : Fin n → Bool), totalWeight G - cutWeight G cut ≤ b →
      ∃ opt : Fin n → Bool, IsLocalMaxCut G opt by
    exact aux (totalWeight G) (fun _ => false) (Nat.sub_le _ _)
  intro b
  induction b with
  | zero =>
    intro cut h0
    have hge : totalWeight G ≤ cutWeight G cut := by omega
    refine ⟨cut, fun v => ?_⟩
    have hle := cutWeight_le_totalWeight G (flipVertex cut v)
    omega
  | succ b ih =>
    intro cut hb
    by_cases hopt : IsLocalMaxCut G cut
    · exact ⟨cut, hopt⟩
    · have hex : ∃ v : Fin n, cutWeight G cut < cutWeight G (flipVertex cut v) := by
        apply Classical.byContradiction
        intro hno
        apply hopt
        intro v
        apply Classical.byContradiction
        intro hlt
        exact hno ⟨v, Nat.lt_of_not_ge hlt⟩
      obtain ⟨v, hinc⟩ := hex
      have hle := cutWeight_le_totalWeight G (flipVertex cut v)
      exact ih (flipVertex cut v) (by omega)

#print axioms pls_local_optimum_exists
#print axioms pls_reduction_sound
#print axioms local_max_cut_exists

end ComplexityTheory.PLSLocalSearch
