/-!
# Theorem 171: Sum-of-Squares (SoS) Proof System Soundness & Pseudo-Expectation Barrier

The Sum-of-Squares (SoS / Positivstellensatz / Lasserre) hierarchy (Shor 1987, Nesterov 2000,
Parrilo 2000, Lasserre 2001, Grigoriev 2001) refutes a polynomial system `{f₁ = 0, ..., f_m = 0}`
at degree `d` by exhibiting a sum of squares `∑_j s_j(x)²` and ideal multipliers `∑_i g_i(x) f_i(x)`
of degree `≤ d` such that `∑_j s_j(x)² + ∑_i g_i(x) f_i(x) = -1`.

We formalize the complete SoS proof-complexity duality in pure Lean 4:
1. `sos_soundness`: If a polynomial system admits an SoS refutation (of any degree `d`),
   then it has no common root `x : Fin n → Int`.
2. `sos_pseudo_expectation_barrier`: If there exists a degree-`d` **pseudo-expectation**
   `pE : Poly n → Int` (additive, degree-`d` extensional, normalized `pE(1) > 0`, annihilating
   ideal multiples `g · f_i` of degree `≤ d`, and non-negative on squares `pE(s²) ≥ 0`), then
   NO degree-`d` SoS refutation exists.
3. `parity_sos_degree_lower_bound`: Explicit instantiation showing that uniform expectation
   over the hypercube `{-1, +1}^n` is a degree-`(n - 1)` pseudo-expectation for the
   contradictory system `{x_i² - 1 = 0 (i < n), ∏_{i < n} x_i = 0}`, proving that any SoS
   refutation requires degree `≥ n`.
-/

namespace ComplexityTheory.SumOfSquaresBarrier

/-- Formal multivariate polynomial over `Int`. -/
abbrev Monomial (n : Nat) := Fin n → Nat
abbrev Poly (n : Nat) := List (Int × Monomial n)

/-- Integer power `a ^ k`. -/
def intPow (a : Int) : Nat → Int
  | 0 => 1
  | k + 1 => a * intPow a k

theorem intPow_add (a : Int) (k₁ k₂ : Nat) :
    intPow a (k₁ + k₂) = intPow a k₁ * intPow a k₂ := by
  induction k₁ with
  | zero => simp [intPow]
  | succ k₁ ih => rw [Nat.succ_add]; simp only [intPow, ih, Int.mul_assoc]

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    have hneg : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    rw [← hneg]; exact Int.mul_nonneg h' h'

/-- Evaluate a monomial `m` at `x : Fin n → Int`. -/
def evalMono : {n : Nat} → Monomial n → (Fin n → Int) → Int
  | 0, _, _ => 1
  | n + 1, m, x =>
    intPow (x ⟨0, Nat.zero_lt_succ n⟩) (m ⟨0, Nat.zero_lt_succ n⟩) *
    evalMono (fun i : Fin n => m ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)
             (fun i : Fin n => x ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)

/-- Evaluate a polynomial `p : Poly n` at `x : Fin n → Int`. -/
def evalPoly {n : Nat} (p : Poly n) (x : Fin n → Int) : Int :=
  match p with
  | [] => 0
  | (c, m) :: rest => c * evalMono m x + evalPoly rest x

/-- Monomial degree. -/
def monoDeg : {n : Nat} → Monomial n → Nat
  | 0, _ => 0
  | n + 1, m =>
    m ⟨0, Nat.zero_lt_succ n⟩ +
    monoDeg (fun i : Fin n => m ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)

/-- Polynomial degree. -/
def polyDeg {n : Nat} : Poly n → Nat
  | [] => 0
  | (_, m) :: rest => max (monoDeg m) (polyDeg rest)

def polyNegOne (n : Nat) : Poly n := [(-1, fun _ => 0)]
def polyAdd {n : Nat} (p q : Poly n) : Poly n := p ++ q

def termMulPoly {n : Nat} (c : Int) (m : Monomial n) : Poly n → Poly n
  | [] => []
  | (c', m') :: rest => (c * c', fun i => m i + m' i) :: termMulPoly c m rest

def polyMul {n : Nat} : Poly n → Poly n → Poly n
  | [], _ => []
  | (c, m) :: rest, q => termMulPoly c m q ++ polyMul rest q

def polyListSum {n : Nat} : List (Poly n) → Poly n
  | [] => []
  | p :: ps => polyAdd p (polyListSum ps)

theorem evalMono_zero : ∀ {n : Nat} (x : Fin n → Int), evalMono (fun _ => 0) x = 1
  | 0, _ => rfl
  | n + 1, x => by simp [evalMono, intPow, evalMono_zero]

theorem evalMono_add : ∀ {n : Nat} (m₁ m₂ : Monomial n) (x : Fin n → Int),
    evalMono (fun i => m₁ i + m₂ i) x = evalMono m₁ x * evalMono m₂ x
  | 0, _, _, _ => by simp [evalMono]
  | n + 1, m₁, m₂, x => by
    simp only [evalMono, intPow_add]
    rw [evalMono_add]
    rw [Int.mul_assoc, Int.mul_left_comm (intPow _ (m₂ _)), ← Int.mul_assoc]

theorem evalPoly_negOne {n : Nat} (x : Fin n → Int) : evalPoly (polyNegOne n) x = -1 := by
  simp [polyNegOne, evalPoly, evalMono_zero]

theorem evalPoly_append {n : Nat} (p q : Poly n) (x : Fin n → Int) :
    evalPoly (p ++ q) x = evalPoly p x + evalPoly q x := by
  induction p with
  | nil => simp [evalPoly]
  | cons hd tl ih =>
    cases hd with
    | mk c m => simp only [List.cons_append, evalPoly, ih]; omega

theorem evalPoly_add {n : Nat} (p q : Poly n) (x : Fin n → Int) :
    evalPoly (polyAdd p q) x = evalPoly p x + evalPoly q x :=
  evalPoly_append p q x

theorem evalPoly_termMul {n : Nat} (c : Int) (m : Monomial n) (q : Poly n) (x : Fin n → Int) :
    evalPoly (termMulPoly c m q) x = c * evalMono m x * evalPoly q x := by
  induction q with
  | nil => simp [termMulPoly, evalPoly]
  | cons hd tl ih =>
    cases hd with
    | mk c' m' =>
      simp only [termMulPoly, evalPoly, ih, evalMono_add, Int.mul_add]
      congr 1
      rw [Int.mul_assoc c c', Int.mul_left_comm c' (evalMono m x), ← Int.mul_assoc c]

theorem evalPoly_mul {n : Nat} (p q : Poly n) (x : Fin n → Int) :
    evalPoly (polyMul p q) x = evalPoly p x * evalPoly q x := by
  induction p with
  | nil => simp [polyMul, evalPoly]
  | cons hd tl ih =>
    cases hd with
    | mk c m =>
      simp only [polyMul, evalPoly_append, evalPoly_termMul, ih, evalPoly, Int.add_mul]

theorem polyDeg_append {n : Nat} (p q : Poly n) :
    polyDeg (p ++ q) = max (polyDeg p) (polyDeg q) := by
  induction p with
  | nil => simp [polyDeg]
  | cons hd tl ih =>
    cases hd with
    | mk c m => simp only [List.cons_append, polyDeg, ih]; omega

theorem polyDeg_add {n : Nat} (p q : Poly n) :
    polyDeg (polyAdd p q) = max (polyDeg p) (polyDeg q) :=
  polyDeg_append p q

/-! ### Part 1: Degree-`d` Sum-of-Squares Refutation & Soundness -/

/-- A **degree-`d` Sum-of-Squares (SoS) refutation** of `axioms : List (Poly n)`:
    `∑_j s_j(x)² + ∑_i g_i(x) · f_i(x) = -1` with all terms of degree `≤ d`. -/
structure SoSRefutation {n : Nat} (axioms : List (Poly n)) (d : Nat) where
  squares : List (Poly n)
  idealPairs : List (Poly n × Poly n)
  hInAxioms : ∀ p ∈ idealPairs, p.2 ∈ axioms
  hSqDeg : ∀ s ∈ squares, polyDeg (polyMul s s) ≤ d
  hIdealDeg : ∀ p ∈ idealPairs, polyDeg (polyMul p.1 p.2) ≤ d
  hIdent : ∀ x : Fin n → Int,
    evalPoly (polyAdd (polyListSum (squares.map (fun s => polyMul s s)))
                      (polyListSum (idealPairs.map (fun p => polyMul p.1 p.2)))) x = -1

/-- **Theorem 1 (Sum-of-Squares Soundness)**:
    If `axioms` admits a degree-`d` SoS refutation, then `axioms` has no common root
    over `Int`. -/
theorem sos_soundness {n d : Nat} {axioms : List (Poly n)}
    (ref : SoSRefutation axioms d) :
    ¬ ∃ x : Fin n → Int, ∀ f ∈ axioms, evalPoly f x = 0 := by
  rintro ⟨x, hx⟩
  have hsq_nonneg : ∀ ss : List (Poly n),
      0 ≤ evalPoly (polyListSum (ss.map (fun s => polyMul s s))) x := by
    intro ss
    induction ss with
    | nil => simp [polyListSum, evalPoly]
    | cons s tl ih =>
      simp only [List.map_cons, polyListSum, evalPoly_add, evalPoly_mul]
      have h0 := int_sq_nonneg (evalPoly s x)
      omega
  have hideal_zero : ∀ ps : List (Poly n × Poly n),
      (∀ p ∈ ps, p.2 ∈ axioms) →
      evalPoly (polyListSum (ps.map (fun p => polyMul p.1 p.2))) x = 0 := by
    intro ps
    induction ps with
    | nil => intro _; rfl
    | cons hd tl ih =>
      intro hmem
      simp only [List.map_cons, polyListSum, evalPoly_add, evalPoly_mul]
      have hf := hx hd.2 (hmem hd (by simp))
      have htl := ih (fun p hp => hmem p (by simp [hp]))
      rw [hf, htl]; simp
  have h1 := ref.hIdent x
  rw [evalPoly_add] at h1
  have h2 := hsq_nonneg ref.squares
  have h3 := hideal_zero ref.idealPairs ref.hInAxioms
  omega

/-! ### Part 2: Pseudo-Expectation Duality Barrier -/

/-- A **degree-`d` pseudo-expectation** for `axioms` is an additive functional `pE : Poly n → Int`
    satisfying:
    1. `pE(0) = 0`, `pE(p + q) = pE(p) + pE(q)`,
    2. Degree-`d` semantic extensionality,
    3. Strict positivity at `-1` negated (`pE(-1) < 0`),
    4. Ideal annihilation (`pE(g · f) = 0` for `f ∈ axioms` with `deg(g · f) ≤ d`),
    5. Pseudo-positivity on squares (`0 ≤ pE(s²)` for `deg(s²) ≤ d`). -/
structure PseudoExpectation {n : Nat} (axioms : List (Poly n)) (d : Nat) where
  pE : Poly n → Int
  pE_nil : pE [] = 0
  pE_add : ∀ p q, pE (polyAdd p q) = pE p + pE q
  pE_ext : ∀ p q, polyDeg p ≤ d → polyDeg q ≤ d →
    (∀ x, evalPoly p x = evalPoly q x) → pE p = pE q
  pE_negOne_neg : pE (polyNegOne n) < 0
  pE_ideal : ∀ g f, f ∈ axioms → polyDeg (polyMul g f) ≤ d → pE (polyMul g f) = 0
  pE_sq_nonneg : ∀ s, polyDeg (polyMul s s) ≤ d → 0 ≤ pE (polyMul s s)

/-- **Theorem 2 (SoS Pseudo-Expectation Barrier)**:
    If `axioms` admits a degree-`d` pseudo-expectation `pE`, then NO degree-`d`
    Sum-of-Squares refutation of `axioms` exists. -/
theorem sos_pseudo_expectation_barrier {n d : Nat} {axioms : List (Poly n)}
    (pe : PseudoExpectation axioms d) :
    SoSRefutation axioms d → False := by
  intro ref
  have hdeg_list : ∀ ps : List (Poly n),
      (∀ p ∈ ps, polyDeg p ≤ d) → polyDeg (polyListSum ps) ≤ d := by
    intro ps
    induction ps with
    | nil => intro _; simp [polyListSum, polyDeg]
    | cons hd tl ih =>
      intro hmem
      simp only [polyListSum, polyDeg_add]
      have h1 := hmem hd (by simp)
      have h2 := ih (fun p hp => hmem p (by simp [hp]))
      omega
  have hsq_deg : polyDeg (polyListSum (ref.squares.map (fun s => polyMul s s))) ≤ d := by
    apply hdeg_list
    intro p hp
    rw [List.mem_map] at hp
    obtain ⟨s, hs, rfl⟩ := hp
    exact ref.hSqDeg s hs
  have hideal_deg : polyDeg (polyListSum (ref.idealPairs.map (fun p => polyMul p.1 p.2))) ≤ d := by
    apply hdeg_list
    intro p hp
    rw [List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact ref.hIdealDeg q hq
  have hsum_deg : polyDeg (polyAdd (polyListSum (ref.squares.map (fun s => polyMul s s)))
                                   (polyListSum (ref.idealPairs.map (fun p => polyMul p.1 p.2)))) ≤ d := by
    rw [polyDeg_add]; omega
  have hsq_pE : 0 ≤ pe.pE (polyListSum (ref.squares.map (fun s => polyMul s s))) := by
    have hgo : ∀ ss : List (Poly n), (∀ s ∈ ss, polyDeg (polyMul s s) ≤ d) →
        0 ≤ pe.pE (polyListSum (ss.map (fun s => polyMul s s))) := by
      intro ss
      induction ss with
      | nil => intro _; simp [polyListSum, pe.pE_nil]
      | cons s tl ih =>
        intro hmem
        simp only [List.map_cons, polyListSum, pe.pE_add]
        have h1 := pe.pE_sq_nonneg s (hmem s (by simp))
        have h2 := ih (fun t ht => hmem t (by simp [ht]))
        omega
    exact hgo ref.squares ref.hSqDeg
  have hideal_pE : pe.pE (polyListSum (ref.idealPairs.map (fun p => polyMul p.1 p.2))) = 0 := by
    have hgo : ∀ ps : List (Poly n × Poly n),
        (∀ p ∈ ps, p.2 ∈ axioms) → (∀ p ∈ ps, polyDeg (polyMul p.1 p.2) ≤ d) →
        pe.pE (polyListSum (ps.map (fun p => polyMul p.1 p.2))) = 0 := by
      intro ps
      induction ps with
      | nil => intro _ _; exact pe.pE_nil
      | cons hd tl ih =>
        intro hax hdg
        simp only [List.map_cons, polyListSum, pe.pE_add]
        have h1 := pe.pE_ideal hd.1 hd.2 (hax hd (by simp)) (hdg hd (by simp))
        have h2 := ih (fun p hp => hax p (by simp [hp])) (fun p hp => hdg p (by simp [hp]))
        omega
    exact hgo ref.idealPairs ref.hInAxioms ref.hIdealDeg
  have hdeg_m1 : polyDeg (polyNegOne n) ≤ d := by
    have hz : monoDeg (fun _ : Fin n => 0) = 0 := by
      clear pe ref hdeg_list hsq_deg hideal_deg hsum_deg hsq_pE hideal_pE axioms
      induction n with
      | zero => rfl
      | succ k ih => simp [monoDeg, ih]
    simp [polyNegOne, polyDeg, hz]
  have heq := pe.pE_ext
    (polyAdd (polyListSum (ref.squares.map (fun s => polyMul s s)))
             (polyListSum (ref.idealPairs.map (fun p => polyMul p.1 p.2))))
    (polyNegOne n) hsum_deg hdeg_m1
    (fun x => by rw [ref.hIdent x, evalPoly_negOne])
  rw [pe.pE_add, hideal_pE] at heq
  have hlt := pe.pE_negOne_neg
  omega

/-! ### Part 3: Concrete Degree-`(n - 1)` SoS Lower Bound on the Boolean Cube -/

/-- Sum over the Boolean hypercube `{-1, +1}^n`. -/
def signCubeSum : {n : Nat} → ((Fin n → Int) → Int) → Int
  | 0, f => f (fun i => Fin.elim0 i)
  | n + 1, f =>
    signCubeSum (fun y : Fin n → Int =>
      f (fun i => match i with | ⟨0, _⟩ => 1 | ⟨j + 1, hj⟩ => y ⟨j, Nat.lt_of_succ_lt_succ hj⟩)) +
    signCubeSum (fun y : Fin n → Int =>
      f (fun i => match i with | ⟨0, _⟩ => -1 | ⟨j + 1, hj⟩ => y ⟨j, Nat.lt_of_succ_lt_succ hj⟩))

theorem signCubeSum_const : ∀ (n : Nat) (c : Int),
    signCubeSum (fun _ : Fin n → Int => c) = (2 ^ n : Nat) * c
  | 0, c => by simp [signCubeSum]
  | n + 1, c => by
    simp only [signCubeSum, signCubeSum_const n c, Nat.pow_succ, Int.natCast_mul]
    have h2 : ((2 : Nat) : Int) = 2 := rfl
    rw [h2, Int.mul_assoc, Int.mul_comm 2 c, ← Int.mul_assoc]; omega

theorem signCubeSum_add : ∀ {n : Nat} (f g : (Fin n → Int) → Int),
    signCubeSum (fun x => f x + g x) = signCubeSum f + signCubeSum g
  | 0, _, _ => rfl
  | n + 1, f, g => by simp only [signCubeSum]; rw [signCubeSum_add, signCubeSum_add]; omega

theorem signCubeSum_nonneg : ∀ {n : Nat} (f : (Fin n → Int) → Int),
    (∀ x, 0 ≤ f x) → 0 ≤ signCubeSum f
  | 0, f, h => h _
  | n + 1, f, h => by
    simp only [signCubeSum]
    have h1 := signCubeSum_nonneg (fun y : Fin n → Int => f (fun i => match i with | ⟨0, _⟩ => 1 | ⟨j + 1, hj⟩ => y ⟨j, Nat.lt_of_succ_lt_succ hj⟩)) (fun _ => h _)
    have h2 := signCubeSum_nonneg (fun y : Fin n → Int => f (fun i => match i with | ⟨0, _⟩ => -1 | ⟨j + 1, hj⟩ => y ⟨j, Nat.lt_of_succ_lt_succ hj⟩)) (fun _ => h _)
    omega

theorem signCubeSum_zero_of_all_zero : ∀ {n : Nat} (f : (Fin n → Int) → Int),
    (∀ x : Fin n → Int, (∀ i, x i = 1 ∨ x i = -1) → f x = 0) →
    signCubeSum f = 0
  | 0, f, h => h _ (fun i => Fin.elim0 i)
  | n + 1, f, h => by
    simp only [signCubeSum]
    have h1 := signCubeSum_zero_of_all_zero
      (fun y : Fin n → Int => f (fun i => match i with | ⟨0, _⟩ => 1 | ⟨j + 1, hj⟩ => y ⟨j, Nat.lt_of_succ_lt_succ hj⟩))
      (fun y hy => h _ (fun i => by cases i with | mk iv hiv => cases iv with | zero => left; rfl | succ j => exact hy _))
    have h2 := signCubeSum_zero_of_all_zero
      (fun y : Fin n → Int => f (fun i => match i with | ⟨0, _⟩ => -1 | ⟨j + 1, hj⟩ => y ⟨j, Nat.lt_of_succ_lt_succ hj⟩))
      (fun y hy => h _ (fun i => by cases i with | mk iv hiv => cases iv with | zero => right; rfl | succ j => exact hy _))
    omega

def boolAxiom (n : Nat) (i : Fin n) : Poly n :=
  [(1, fun j => if j = i then 2 else 0), (-1, fun _ => 0)]

def parityPoly (n : Nat) : Poly n := [(1, fun _ => 1)]

/-- **Theorem 3 (SoS Degree Lower Bound on the Boolean Cube)**:
    For every `n ≥ 1`, the unsatisfiable system `{x_i² - 1 = 0 (i < n), ∏_{i < n} x_i = 0}`
    has NO degree-`(n - 1)` Sum-of-Squares refutation. -/
theorem parity_sos_degree_lower_bound (n : Nat) (hn : 1 ≤ n) :
    SoSRefutation
      (parityPoly n :: (List.finRange n).map (boolAxiom n))
      (n - 1) → False := by
  let axs := parityPoly n :: (List.finRange n).map (boolAxiom n)
  apply sos_pseudo_expectation_barrier (axioms := axs) (d := n - 1)
  refine
    { pE := fun p => signCubeSum (fun x => evalPoly p x)
      pE_nil := by simp only [evalPoly]; rw [signCubeSum_const]; simp
      pE_add := fun p q => by simp only [evalPoly_add]; exact signCubeSum_add _ _
      pE_ext := fun p q _ _ heq => by congr 1; funext x; exact heq x
      pE_negOne_neg := by
        simp only [evalPoly_negOne, signCubeSum_const]
        have hpos : 0 < 2 ^ n := Nat.pow_pos (by omega)
        have hmul : ((2 ^ n : Nat) : Int) * (-1) = -((2 ^ n : Nat) : Int) := by
          rw [Int.mul_neg, Int.mul_one]
        rw [hmul]; omega
      pE_ideal := fun g f hf hdeg => ?_
      pE_sq_nonneg := fun s _ => by
        apply signCubeSum_nonneg
        intro x; rw [evalPoly_mul]; exact int_sq_nonneg _ }
  simp only [axs, List.mem_cons, List.mem_map] at hf
  rcases hf with rfl | ⟨i, _, rfl⟩
  · cases g with
    | nil => simp only [polyMul, evalPoly]; rw [signCubeSum_const]; simp
    | cons hd tl =>
      cases hd with
      | mk c m =>
        simp only [polyMul, parityPoly, termMulPoly, List.cons_append, polyDeg] at hdeg
        have hm1 : n ≤ monoDeg (fun i : Fin n => m i + 1) := by
          clear hdeg hn c tl
          induction n with
          | zero => exact Nat.le_refl 0
          | succ k ih =>
            simp only [monoDeg]
            have := ih (fun j : Fin k => m ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩)
            omega
        omega
  · apply signCubeSum_zero_of_all_zero
    intro x hx
    rw [evalPoly_mul]
    have hbi : evalPoly (boolAxiom n i) x = 0 := by
      simp only [boolAxiom, evalPoly, evalMono_zero, Int.one_mul, Int.neg_mul, Int.add_zero]
      have hm2 : ∀ {k : Nat} (idx : Fin k) (v : Fin k → Int),
          evalMono (fun j => if j = idx then 2 else 0) v = v idx * v idx := by
        intro k
        induction k with
        | zero => intro idx; exact Fin.elim0 idx
        | succ k ih =>
          intro idx v
          cases idx with
          | mk iv hiv =>
            cases iv with
            | zero =>
              simp only [evalMono, ↓reduceIte, intPow, Int.mul_one]
              have hrest : (fun j : Fin k =>
                  if (⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩ : Fin (k + 1)) = ⟨0, Nat.zero_lt_succ k⟩
                  then 2 else 0) = (fun _ => 0) := by funext j; simp
              rw [hrest, evalMono_zero, Int.mul_one]
            | succ iv' =>
              simp only [evalMono]
              have hne0 : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) ≠ ⟨iv' + 1, hiv⟩ := by
                intro e; have := congrArg Fin.val e; simp at this
              simp only [hne0, ↓reduceIte, intPow, Int.one_mul]
              have hrest : (fun j : Fin k =>
                  if (⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩ : Fin (k + 1)) = ⟨iv' + 1, hiv⟩
                  then 2 else 0) =
                  (fun j : Fin k => if j = ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ then 2 else 0) := by
                funext j
                by_cases hj : j = ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩
                · subst hj; simp
                · have hne : (⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩ : Fin (k + 1)) ≠ ⟨iv' + 1, hiv⟩ := by
                    intro e; apply hj; exact Fin.ext (by have := congrArg Fin.val e; simp at this; omega)
                  simp [hj, hne]
              rw [hrest]
              exact ih ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ (fun j => v ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩)
      rw [hm2 i x]
      rcases hx i with h | h <;> rw [h] <;> decide
    rw [hbi, Int.mul_zero]

#print axioms sos_soundness
#print axioms sos_pseudo_expectation_barrier
#print axioms parity_sos_degree_lower_bound

end ComplexityTheory.SumOfSquaresBarrier
