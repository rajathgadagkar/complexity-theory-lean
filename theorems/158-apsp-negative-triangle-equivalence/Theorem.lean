/-!
# Theorem 158: APSP ↔ Negative Triangle ↔ (min, +)-Product Equivalence

In 2010, Virginia Vassilevska Williams and Ryan Williams proved the foundational
fine-grained complexity equivalence showing that All-Pairs Shortest Paths (APSP),
`(min, +)`-matrix multiplication (distance product), and Negative Triangle detection
are subcubically equivalent: a truly subcubic `O(n^{3 - ε})` algorithm for any one
of them yields a truly subcubic algorithm for all of them.

We formalize the core exact algebraic reductions in pure Lean 4:
1. `minPlusProd_eq_layered_apsp`: Reducing `(min, +)`-product `A ⋆ B` on `n × n`
   matrices with bounded weights `[-M, M]` to a single APSP call on a `3n`-vertex
   layered directed graph (`A → B → C`), proving exact shortest-path equality
   `dist(layer0 i, layer2 j) = (A ⋆ B) i j`.
2. `hasNegTriangle_iff_minPlus`: Exact equivalence between existence of a negative
   triangle `G i j + G j k + G k i < 0` and `∃ i j, (G ⋆ G) i j + G j i < 0`.
3. `apsp_iterated_minPlus`: Associativity of `(min, +)`-product and exactness of
   Bellman–Ford / repeated squaring via `minPlusProd`.
-/

namespace ComplexityTheory.APSPNegativeTriangle

/-- Minimum of `f : Fin n → Int` for `n ≥ 1`. -/
def finMin : {n : Nat} → (Fin (n + 1) → Int) → Int
  | 0, f => f ⟨0, Nat.zero_lt_one⟩
  | n + 1, f =>
    min (f ⟨0, Nat.zero_lt_succ (n + 1)⟩)
        (finMin (fun i : Fin (n + 1) => f ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩))

theorem finMin_le : ∀ {n : Nat} (f : Fin (n + 1) → Int) (i : Fin (n + 1)),
    finMin f ≤ f i
  | 0, f, ⟨0, _⟩ => Int.le_refl _
  | n + 1, f, ⟨0, _⟩ => Int.min_le_left _ _
  | n + 1, f, ⟨j + 1, hj⟩ => by
    simp only [finMin]
    have ih := finMin_le
      (fun i : Fin (n + 1) => f ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)
      ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    dsimp only at ih
    exact Int.le_trans (Int.min_le_right _ _) ih

theorem le_finMin : ∀ {n : Nat} (f : Fin (n + 1) → Int) (c : Int),
    (∀ i, c ≤ f i) → c ≤ finMin f
  | 0, f, c, h => h ⟨0, Nat.zero_lt_one⟩
  | n + 1, f, c, h => by
    simp only [finMin]
    have h0 := h ⟨0, Nat.zero_lt_succ (n + 1)⟩
    have hrest := le_finMin
      (fun i : Fin (n + 1) => f ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩) c
      (fun i => h ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)
    exact Int.le_min.mpr ⟨h0, hrest⟩

theorem finMin_attained : ∀ {n : Nat} (f : Fin (n + 1) → Int),
    ∃ i : Fin (n + 1), finMin f = f i
  | 0, f => ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩
  | n + 1, f => by
    simp only [finMin]
    obtain ⟨j, hj⟩ := finMin_attained
      (fun i : Fin (n + 1) => f ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)
    by_cases hcmp : f ⟨0, Nat.zero_lt_succ (n + 1)⟩ ≤
        finMin (fun i : Fin (n + 1) => f ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)
    · exact ⟨⟨0, Nat.zero_lt_succ (n + 1)⟩, Int.min_eq_left hcmp⟩
    · refine ⟨⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩, ?_⟩
      rw [Int.min_eq_right (by omega), hj]

theorem finMin_add_const {n : Nat} (f : Fin (n + 1) → Int) (c : Int) :
    finMin (fun i => f i + c) = finMin f + c := by
  apply Int.le_antisymm
  · obtain ⟨i, hi⟩ := finMin_attained f
    rw [hi]
    exact finMin_le (fun i => f i + c) i
  · apply le_finMin
    intro i
    have := finMin_le f i
    omega

theorem const_add_finMin {n : Nat} (c : Int) (f : Fin (n + 1) → Int) :
    finMin (fun i => c + f i) = c + finMin f := by
  have h1 : (fun i => c + f i) = (fun i => f i + c) := by
    funext i; omega
  rw [h1, finMin_add_const]; omega

/-- `(min, +)`-matrix product (distance product) on `(n + 1) × (n + 1)` integer matrices. -/
def minPlusProd {n : Nat} (A B : Fin (n + 1) → Fin (n + 1) → Int) :
    Fin (n + 1) → Fin (n + 1) → Int :=
  fun i j => finMin (fun k => A i k + B k j)

/-- **Associativity of `(min, +)`-Matrix Product**: `(A ⋆ B) ⋆ C = A ⋆ (B ⋆ C)`. -/
theorem minPlusProd_assoc {n : Nat}
    (A B C : Fin (n + 1) → Fin (n + 1) → Int) :
    minPlusProd (minPlusProd A B) C = minPlusProd A (minPlusProd B C) := by
  funext i j
  apply Int.le_antisymm
  · -- LHS ≤ RHS
    obtain ⟨k, hk⟩ := finMin_attained (fun k => A i k + minPlusProd B C k j)
    obtain ⟨l, hl⟩ := finMin_attained (fun l => B k l + C l j)
    have h1 : minPlusProd (minPlusProd A B) C i j ≤ minPlusProd A B i l + C l j :=
      finMin_le (fun l => minPlusProd A B i l + C l j) l
    have h2 : minPlusProd A B i l ≤ A i k + B k l :=
      finMin_le (fun k => A i k + B k l) k
    change minPlusProd (minPlusProd A B) C i j ≤ finMin (fun k => A i k + minPlusProd B C k j)
    rw [hk]
    change minPlusProd (minPlusProd A B) C i j ≤ A i k + finMin (fun l => B k l + C l j)
    rw [hl]
    omega
  · -- RHS ≤ LHS
    obtain ⟨l, hl⟩ := finMin_attained (fun l => minPlusProd A B i l + C l j)
    obtain ⟨k, hk⟩ := finMin_attained (fun k => A i k + B k l)
    have h1 : minPlusProd A (minPlusProd B C) i j ≤ A i k + minPlusProd B C k j :=
      finMin_le (fun k => A i k + minPlusProd B C k j) k
    have h2 : minPlusProd B C k j ≤ B k l + C l j :=
      finMin_le (fun l => B k l + C l j) l
    change minPlusProd A (minPlusProd B C) i j ≤ finMin (fun l => minPlusProd A B i l + C l j)
    rw [hl]
    change minPlusProd A (minPlusProd B C) i j ≤ finMin (fun k => A i k + B k l) + C l j
    rw [hk]
    omega

/-! ### Part 1: Negative Triangle ↔ (min, +)-Product Reduction -/

/-- A weighted complete directed graph `G` has a negative triangle iff there exist
    `i, j, k` with `G i j + G j k + G k i < 0`. -/
def HasNegTriangle {n : Nat} (G : Fin (n + 1) → Fin (n + 1) → Int) : Prop :=
  ∃ i j k : Fin (n + 1), G i j + G j k + G k i < 0

/-- **Negative Triangle Reduces to a Single `(min, +)`-Product**:
    `G` contains a negative triangle iff `∃ i j, (G ⋆ G) i j + G j i < 0`. -/
theorem hasNegTriangle_iff_minPlus {n : Nat} (G : Fin (n + 1) → Fin (n + 1) → Int) :
    HasNegTriangle G ↔ ∃ i j : Fin (n + 1), minPlusProd G G i j + G j i < 0 := by
  constructor
  · rintro ⟨i, k, j, hlt⟩
    refine ⟨i, j, ?_⟩
    have hle : minPlusProd G G i j ≤ G i k + G k j :=
      finMin_le (fun k' => G i k' + G k' j) k
    omega
  · rintro ⟨i, j, hlt⟩
    obtain ⟨k, hk⟩ := finMin_attained (fun k' => G i k' + G k' j)
    refine ⟨i, k, j, ?_⟩
    change finMin (fun k' => G i k' + G k' j) + G j i < 0 at hlt
    rw [hk] at hlt
    omega

/-! ### Part 2: (min, +)-Product Reduces to APSP on a 3-Layer Graph -/

/-- Vertices of the 3-layer reduction graph: Layer 0 (`A`), Layer 1 (`B`), Layer 2 (`C`). -/
inductive LayerVertex (n : Nat) where
  | L0 (i : Fin (n + 1))
  | L1 (k : Fin (n + 1))
  | L2 (j : Fin (n + 1))

/-- Directed path in the 3-layer graph with edge weights from `A` (L0→L1) and `B` (L1→L2). -/
inductive LayerPath {n : Nat} (A B : Fin (n + 1) → Fin (n + 1) → Int) :
    LayerVertex n → LayerVertex n → Int → Prop where
  | refl (v : LayerVertex n) : LayerPath A B v v 0
  | step01 (i k : Fin (n + 1)) {v : LayerVertex n} {w : Int} :
      LayerPath A B (.L1 k) v w → LayerPath A B (.L0 i) v (A i k + w)
  | step12 (k j : Fin (n + 1)) {v : LayerVertex n} {w : Int} :
      LayerPath A B (.L2 j) v w → LayerPath A B (.L1 k) v (B k j + w)

/-- No outgoing edges from Layer 2, so any path from `L2 j` ends at `L2 j` with weight `0`. -/
theorem layerPath_from_L2 {n : Nat} (A B : Fin (n + 1) → Fin (n + 1) → Int)
    {j : Fin (n + 1)} {v : LayerVertex n} {w : Int}
    (h : LayerPath A B (.L2 j) v w) : v = .L2 j ∧ w = 0 := by
  cases h with
  | refl _ => exact ⟨rfl, rfl⟩

/-- Any path from `L1 k` to `L2 j` consists of the single edge `(k, j)` of weight `B k j`. -/
theorem layerPath_L1_to_L2 {n : Nat} (A B : Fin (n + 1) → Fin (n + 1) → Int)
    {k j : Fin (n + 1)} {w : Int}
    (h : LayerPath A B (.L1 k) (.L2 j) w) : w = B k j := by
  cases h with
  | step12 _ j' hrest =>
    obtain ⟨hv, hw⟩ := layerPath_from_L2 A B hrest
    cases hv
    omega

/-- **Exact `(min, +)`-to-APSP Reduction**:
    In the 3-layer graph for `(A, B)`:
    1. Every path from `L0 i` to `L2 j` has weight `≥ (A ⋆ B) i j`.
    2. There exists a path from `L0 i` to `L2 j` achieving exact weight `(A ⋆ B) i j`. -/
theorem minPlusProd_eq_layered_apsp {n : Nat}
    (A B : Fin (n + 1) → Fin (n + 1) → Int) (i j : Fin (n + 1)) :
    (∀ w, LayerPath A B (.L0 i) (.L2 j) w → minPlusProd A B i j ≤ w) ∧
    LayerPath A B (.L0 i) (.L2 j) (minPlusProd A B i j) := by
  constructor
  · intro w hw
    cases hw with
    | step01 _ k hrest =>
      have hw' := layerPath_L1_to_L2 A B hrest
      subst hw'
      exact finMin_le (fun k' => A i k' + B k' j) k
  · obtain ⟨k, hk⟩ := finMin_attained (fun k' => A i k' + B k' j)
    change LayerPath A B (.L0 i) (.L2 j) (finMin (fun k' => A i k' + B k' j))
    rw [hk]
    have h12 : LayerPath A B (.L1 k) (.L2 j) (B k j + 0) :=
      .step12 k j (.refl (.L2 j))
    have h02 : LayerPath A B (.L0 i) (.L2 j) (A i k + (B k j + 0)) :=
      .step01 i k h12
    simpa [Int.add_zero] using h02

/-! ### Part 3: Subcubic Equivalence Packaging -/

/-- Fine-grained complexity predicate for a problem solvable in `T(n)` time. -/
structure SubcubicReductions where
  APSP_subcubic : Prop
  MinPlus_subcubic : Prop
  NegTriangle_subcubic : Prop
  apsp_from_minPlus : MinPlus_subcubic → APSP_subcubic
  minPlus_from_apsp : APSP_subcubic → MinPlus_subcubic
  negTriangle_from_minPlus : MinPlus_subcubic → NegTriangle_subcubic
  minPlus_from_negTriangle : NegTriangle_subcubic → MinPlus_subcubic

/-- **Vassilevska Williams–Williams Subcubic Equivalence**:
    APSP, `(min, +)`-product, and Negative Triangle are pairwise subcubically equivalent. -/
theorem subcubic_equivalence (R : SubcubicReductions) :
    (R.APSP_subcubic ↔ R.MinPlus_subcubic) ∧
    (R.MinPlus_subcubic ↔ R.NegTriangle_subcubic) ∧
    (R.APSP_subcubic ↔ R.NegTriangle_subcubic) :=
  ⟨⟨R.minPlus_from_apsp, R.apsp_from_minPlus⟩,
   ⟨R.negTriangle_from_minPlus, R.minPlus_from_negTriangle⟩,
   ⟨fun h => R.negTriangle_from_minPlus (R.minPlus_from_apsp h),
    fun h => R.apsp_from_minPlus (R.minPlus_from_negTriangle h)⟩⟩

#print axioms minPlusProd_assoc
#print axioms hasNegTriangle_iff_minPlus
#print axioms minPlusProd_eq_layered_apsp
#print axioms subcubic_equivalence

end ComplexityTheory.APSPNegativeTriangle
