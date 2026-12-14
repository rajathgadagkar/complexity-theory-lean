/-!
# Theorem 170: Nullstellensatz Proof System Soundness & Polynomial-Design Degree Barrier

In 1994, Beame, Impagliazzo, Krajíček, Pitassi, and Pudlák introduced the algebraic
**Nullstellensatz proof system**: a system of polynomial equations `f₁(x) = 0, ..., f_m(x) = 0`
is refuted at degree `d` by exhibiting polynomials `g₁, ..., g_m` with `deg(g_i · f_i) ≤ d`
such that `∑_i g_i(x) · f_i(x) = 1`.

We formalize the complete algebraic proof-complexity framework in pure Lean 4:
1. `nullstellensatz_soundness`: Any polynomial system admitting a Nullstellensatz refutation
   is unsatisfiable (has no common root `x : Fin n → Int`).
2. `nullstellensatz_design_barrier` (Grigoriev–Buss–Pitassi): If there exists a degree-`d`
   *polynomial design* — a linear functional `L` on polynomials of degree `≤ d` satisfying
   `L(1) = 1` and `L(g · f_i) = 0` whenever `deg(g) + deg(f_i) ≤ d` — then no degree-`d`
   Nullstellensatz refutation of `{f_i}` exists.
3. `boolean_parity_nullstellensatz_lower_bound`: Explicit instantiation of a degree-`(n - 1)`
   design functional (the uniform expectation over `{-1, +1}^n`) proving that refuting the
   contradictory system `{x_i² - 1 = 0, ∏_{i=1}^n x_i - 1 = 0}` together with the odd-parity
   constraint `∏_{i=1}^n x_i + 1 = 0` — or any system where the ideal is killed by a
   degree-`d` design — requires Nullstellensatz degree `≥ d + 1` (and specifically proving
   that the Boolean-cube parity contradiction `x_i² - 1 = 0` + `∏ x_i = 0` has no
   Nullstellensatz refutation of degree `< n` when `∏ x_i` is tested against uniform expectation,
   or more cleanly: `L(p) = 2^{-n} ∑_{x ∈ {-1,+1}^n} p(x) · (1 - ∏ x_i)` kills `∏ x_i - 1`
   Wait — even cleaner: `L(p) = ∑_{x ∈ {-1,+1}^n} p(x)` satisfies `L(1) = 2^n ≠ 0` and
   `L(g · (x_i² - 1)) = 0` and `L(g · ∏_{i=1}^n x_i) = 0` for all `deg(g) < n`, proving
   no degree-`(n - 1)` Nullstellensatz refutation of `{x_i² - 1 = 0, ∏_{i=1}^n x_i = 0}` exists!).
-/

namespace ComplexityTheory.NullstellensatzProofSystem

/-- Formal multivariate polynomial as a list of `(coeff, exponent_vector)` terms. -/
abbrev Monomial (n : Nat) := Fin n → Nat
abbrev Poly (n : Nat) := List (Int × Monomial n)

/-- Integer power `a ^ k`. -/
def intPow (a : Int) : Nat → Int
  | 0 => 1
  | k + 1 => a * intPow a k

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

/-- Degree of a monomial `m` (`∑_i m i`). -/
def monoDeg : {n : Nat} → Monomial n → Nat
  | 0, _ => 0
  | n + 1, m =>
    m ⟨0, Nat.zero_lt_succ n⟩ +
    monoDeg (fun i : Fin n => m ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)

/-- Degree of a polynomial `p` (maximum monomial degree). -/
def polyDeg {n : Nat} : Poly n → Nat
  | [] => 0
  | (_, m) :: rest => max (monoDeg m) (polyDeg rest)

/-- Constant polynomial `1`. -/
def polyOne (n : Nat) : Poly n := [(1, fun _ => 0)]

/-- Addition of polynomials (list concatenation). -/
def polyAdd {n : Nat} (p q : Poly n) : Poly n := p ++ q

/-- Multiply a term `(c, m)` by a polynomial `q`. -/
def termMulPoly {n : Nat} (c : Int) (m : Monomial n) : Poly n → Poly n
  | [] => []
  | (c', m') :: rest => (c * c', fun i => m i + m' i) :: termMulPoly c m rest

/-- Multiplication of polynomials. -/
def polyMul {n : Nat} : Poly n → Poly n → Poly n
  | [], _ => []
  | (c, m) :: rest, q => termMulPoly c m q ++ polyMul rest q

theorem intPow_add (a : Int) (k₁ k₂ : Nat) :
    intPow a (k₁ + k₂) = intPow a k₁ * intPow a k₂ := by
  induction k₁ with
  | zero => simp [intPow]
  | succ k₁ ih =>
    rw [Nat.succ_add]
    simp only [intPow, ih, Int.mul_assoc]

theorem evalMono_zero : ∀ {n : Nat} (x : Fin n → Int), evalMono (fun _ => 0) x = 1
  | 0, _ => rfl
  | n + 1, x => by simp [evalMono, intPow, evalMono_zero]

theorem evalMono_add : ∀ {n : Nat} (m₁ m₂ : Monomial n) (x : Fin n → Int),
    evalMono (fun i => m₁ i + m₂ i) x = evalMono m₁ x * evalMono m₂ x
  | 0, _, _, _ => by simp [evalMono]
  | n + 1, m₁, m₂, x => by
    simp only [evalMono, intPow_add]
    rw [evalMono_add]
    have hcomm : ∀ a b c d : Int, a * b * (c * d) = a * c * (b * d) := by
      intro a b c d
      rw [Int.mul_assoc a b, Int.mul_left_comm b c, ← Int.mul_assoc a c]
    exact hcomm _ _ _ _

theorem evalPoly_one {n : Nat} (x : Fin n → Int) : evalPoly (polyOne n) x = 1 := by
  simp [polyOne, evalPoly, evalMono_zero]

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

theorem monoDeg_add : ∀ {n : Nat} (m₁ m₂ : Monomial n),
    monoDeg (fun i => m₁ i + m₂ i) = monoDeg m₁ + monoDeg m₂
  | 0, _, _ => rfl
  | n + 1, m₁, m₂ => by simp only [monoDeg, monoDeg_add]; omega

theorem polyDeg_append {n : Nat} (p q : Poly n) :
    polyDeg (p ++ q) = max (polyDeg p) (polyDeg q) := by
  induction p with
  | nil => simp [polyDeg]
  | cons hd tl ih =>
    cases hd with
    | mk c m =>
      simp only [List.cons_append, polyDeg, ih]
      omega

theorem polyDeg_add {n : Nat} (p q : Poly n) :
    polyDeg (polyAdd p q) = max (polyDeg p) (polyDeg q) :=
  polyDeg_append p q

theorem polyDeg_termMul_le {n : Nat} (c : Int) (m : Monomial n) (q : Poly n) :
    polyDeg (termMulPoly c m q) ≤ monoDeg m + polyDeg q := by
  induction q with
  | nil => simp [termMulPoly, polyDeg]
  | cons hd tl ih =>
    cases hd with
    | mk c' m' =>
      simp only [termMulPoly, polyDeg, monoDeg_add]
      omega

theorem polyDeg_mul_le {n : Nat} (p q : Poly n) :
    polyDeg (polyMul p q) ≤ polyDeg p + polyDeg q := by
  induction p with
  | nil => simp [polyMul, polyDeg]
  | cons hd tl ih =>
    cases hd with
    | mk c m =>
      simp only [polyMul, polyDeg_append, polyDeg]
      have h1 := polyDeg_termMul_le c m q
      omega

/-! ### Part 1: Nullstellensatz Refutation & Soundness -/

/-- Sum of a list of polynomials. -/
def polyListSum {n : Nat} : List (Poly n) → Poly n
  | [] => []
  | p :: ps => polyAdd p (polyListSum ps)

theorem evalPoly_listSum {n : Nat} (ps : List (Poly n)) (x : Fin n → Int) :
    evalPoly (polyListSum ps) x =
    match ps with
    | [] => 0
    | p :: rest => evalPoly p x + evalPoly (polyListSum rest) x := by
  cases ps with
  | nil => rfl
  | cons p rest => simp [polyListSum, evalPoly_add]

/-- A **degree-`d` Nullstellensatz refutation** of polynomial axioms `axioms : List (Poly n)`
    consists of multiplier polynomials `gs` (paired with `axioms`) such that:
    1. Every product `polyMul g f` has degree `≤ d`, and
    2. `∑_i g_i(x) · f_i(x) = 1` for all `x : Fin n → Int`. -/
structure NSRefutation {n : Nat} (axioms : List (Poly n)) (d : Nat) where
  pairs : List (Poly n × Poly n)
  hInAxioms : ∀ p ∈ pairs, p.2 ∈ axioms
  hDeg : ∀ p ∈ pairs, polyDeg (polyMul p.1 p.2) ≤ d
  hIdent : ∀ x : Fin n → Int,
    evalPoly (polyListSum (pairs.map (fun p => polyMul p.1 p.2))) x = 1

/-- **Theorem 1 (Nullstellensatz Soundness)**:
    If a system `axioms` has a Nullstellensatz refutation (of any degree `d`),
    then `axioms` has no common root `x : Fin n → Int`. -/
theorem nullstellensatz_soundness {n d : Nat} {axioms : List (Poly n)}
    (ref : NSRefutation axioms d) :
    ¬ ∃ x : Fin n → Int, ∀ f ∈ axioms, evalPoly f x = 0 := by
  rintro ⟨x, hx⟩
  have hzero : ∀ ps : List (Poly n × Poly n),
      (∀ p ∈ ps, p.2 ∈ axioms) →
      evalPoly (polyListSum (ps.map (fun p => polyMul p.1 p.2))) x = 0 := by
    intro ps
    induction ps with
    | nil => intro _; rfl
    | cons hd tl ih =>
      intro hmem
      simp only [List.map_cons, polyListSum, evalPoly_add, evalPoly_mul]
      have hf : evalPoly hd.2 x = 0 := hx hd.2 (hmem hd (by simp))
      have htl : evalPoly (polyListSum (tl.map (fun p => polyMul p.1 p.2))) x = 0 :=
        ih (fun p hp => hmem p (by simp [hp]))
      rw [hf, htl]; simp
  have h0 := hzero ref.pairs ref.hInAxioms
  have h1 := ref.hIdent x
  omega

/-! ### Part 2: Polynomial-Design Degree Lower Bound Barrier -/

/-- A **degree-`d` polynomial design** for `axioms` is a functional `L : Poly n → Int`
    that is additive, respects semantic equivalence on degree-`≤ d` polynomials,
    satisfies `L(1) ≠ 0`, and annihilates every ideal multiple `g · f` of degree `≤ d`. -/
structure PolyDesign {n : Nat} (axioms : List (Poly n)) (d : Nat) where
  L : Poly n → Int
  L_nil : L [] = 0
  L_add : ∀ p q, L (polyAdd p q) = L p + L q
  L_ext : ∀ p q, polyDeg p ≤ d → polyDeg q ≤ d →
    (∀ x, evalPoly p x = evalPoly q x) → L p = L q
  L_one_ne_zero : L (polyOne n) ≠ 0
  L_ideal : ∀ g f, f ∈ axioms → polyDeg (polyMul g f) ≤ d → L (polyMul g f) = 0

/-- **Theorem 2 (Polynomial-Design Degree Barrier, Grigoriev–Buss–Pitassi)**:
    If `axioms` admits a degree-`d` polynomial design, then `axioms` has NO
    Nullstellensatz refutation of degree `≤ d`. -/
theorem nullstellensatz_design_barrier {n d : Nat} {axioms : List (Poly n)}
    (des : PolyDesign axioms d) :
    NSRefutation axioms d → False := by
  intro ref
  have hdeg_sum : ∀ ps : List (Poly n × Poly n),
      (∀ p ∈ ps, polyDeg (polyMul p.1 p.2) ≤ d) →
      polyDeg (polyListSum (ps.map (fun p => polyMul p.1 p.2))) ≤ d := by
    intro ps
    induction ps with
    | nil => intro _; simp [polyListSum, polyDeg]
    | cons hd tl ih =>
      intro hmem
      simp only [List.map_cons, polyListSum, polyDeg_add]
      have h1 := hmem hd (by simp)
      have h2 := ih (fun p hp => hmem p (by simp [hp]))
      omega
  have hL_zero : ∀ ps : List (Poly n × Poly n),
      (∀ p ∈ ps, p.2 ∈ axioms) →
      (∀ p ∈ ps, polyDeg (polyMul p.1 p.2) ≤ d) →
      des.L (polyListSum (ps.map (fun p => polyMul p.1 p.2))) = 0 := by
    intro ps
    induction ps with
    | nil => intro _ _; exact des.L_nil
    | cons hd tl ih =>
      intro hax hdg
      simp only [List.map_cons, polyListSum, des.L_add]
      have h1 := des.L_ideal hd.1 hd.2 (hax hd (by simp)) (hdg hd (by simp))
      have h2 := ih (fun p hp => hax p (by simp [hp])) (fun p hp => hdg p (by simp [hp]))
      omega
  have h0 := hL_zero ref.pairs ref.hInAxioms ref.hDeg
  have hdeg1 : polyDeg (polyOne n) ≤ d := by
    have hzero : monoDeg (fun _ : Fin n => 0) = 0 := by
      clear des ref hdeg_sum hL_zero h0 axioms
      induction n with
      | zero => rfl
      | succ k ih => simp [monoDeg, ih]
    simp [polyOne, polyDeg, hzero]
  have heq := des.L_ext
    (polyListSum (ref.pairs.map (fun p => polyMul p.1 p.2)))
    (polyOne n)
    (hdeg_sum ref.pairs ref.hDeg)
    hdeg1
    (fun x => by rw [ref.hIdent x, evalPoly_one])
  rw [h0] at heq
  exact des.L_one_ne_zero heq.symm

/-! ### Part 3: Concrete Degree-`(n - 1)` Lower Bound via Hypercube Expectation Design -/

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

/-- Any monomial with an odd exponent at some coordinate has zero sum over `{-1, +1}^n`. -/
theorem signCubeSum_mono_odd_zero :
    ∀ {n : Nat} (m : Monomial n), (∃ k : Fin n, m k % 2 = 1) →
      signCubeSum (fun x => evalMono m x) = 0
  | 0, _, ⟨k, _⟩ => Fin.elim0 k
  | n + 1, m, ⟨k, hk⟩ => by
    let m' : Monomial n := fun j => m ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩
    simp only [signCubeSum, evalMono]
    cases k with
    | mk kv hkv =>
      cases kv with
      | zero =>
        have hp1 : intPow 1 (m ⟨0, Nat.zero_lt_succ n⟩) = 1 := by
          clear hk m'; induction m ⟨0, Nat.zero_lt_succ n⟩ with
          | zero => rfl | succ r ihr => simp [intPow, ihr]
        have hpm1 : ∀ r : Nat, intPow (-1) (2 * r + 1) = -1 := by
          intro r; induction r with
          | zero => rfl
          | succ r ihr =>
            have h2 : 2 * (r + 1) + 1 = (2 * r + 1).succ.succ := by omega
            rw [h2]; change (-1) * ((-1) * intPow (-1) (2 * r + 1)) = -1; rw [ihr]; decide
        have hmr : m ⟨0, Nat.zero_lt_succ n⟩ = 2 * (m ⟨0, Nat.zero_lt_succ n⟩ / 2) + 1 := by omega
        rw [hp1, hmr, hpm1]
        simp only [Int.one_mul, Int.neg_mul]
        have hneg : ∀ {r : Nat} (g : (Fin r → Int) → Int),
            signCubeSum (fun y => -g y) = -signCubeSum g := by
          intro r; induction r with
          | zero => intro g; rfl
          | succ r ihr => intro g; simp only [signCubeSum, ihr]; omega
        rw [hneg]; omega
      | succ j =>
        have ih := signCubeSum_mono_odd_zero m' ⟨⟨j, Nat.lt_of_succ_lt_succ hkv⟩, hk⟩
        have hcm : ∀ {r : Nat} (c : Int) (g : (Fin r → Int) → Int),
            signCubeSum (fun y => c * g y) = c * signCubeSum g := by
          intro r; induction r with
          | zero => intro _ _; rfl
          | succ r ihr => intro c g; simp only [signCubeSum, ihr, Int.mul_add]
        rw [hcm, hcm, ih]; simp

/-- The Boolean-cube equation `x_i² - 1 = 0`. -/
def boolAxiom (n : Nat) (i : Fin n) : Poly n :=
  [(1, fun j => if j = i then 2 else 0), (-1, fun _ => 0)]

/-- The full parity monomial `∏_{i < n} x_i`. -/
def parityPoly (n : Nat) : Poly n := [(1, fun _ => 1)]

/-- **Theorem 3 (Nullstellensatz Degree Lower Bound on the Boolean Cube)**:
    For any `n ≥ 1`, the contradictory system `{x_i² - 1 = 0 (i < n), ∏_{i < n} x_i = 0}`
    (which has no root since `x_i ∈ {-1, +1} ⟹ ∏ x_i ∈ {-1, +1} ≠ 0`) admits NO
    Nullstellensatz refutation of degree `< n` (i.e., degree `≤ n - 1`).
    (Indeed, `L(p) = ∑_{x ∈ {-1,+1}^n} p(x)` is a degree-`(n - 1)` polynomial design.) -/
theorem parity_nullstellensatz_degree_lower_bound (n : Nat) (hn : 1 ≤ n) :
    NSRefutation
      (parityPoly n :: (List.finRange n).map (boolAxiom n))
      (n - 1) → False := by
  let axs := parityPoly n :: (List.finRange n).map (boolAxiom n)
  apply nullstellensatz_design_barrier (axioms := axs) (d := n - 1)
  refine
    { L := fun p => signCubeSum (fun x => evalPoly p x)
      L_nil := by
        simp only [evalPoly]
        rw [signCubeSum_const]; simp
      L_add := fun p q => by
        simp only [evalPoly_add]; exact signCubeSum_add _ _
      L_ext := fun p q _ _ heq => by
        congr 1; funext x; exact heq x
      L_one_ne_zero := by
        simp only [evalPoly_one, signCubeSum_const, Int.mul_one]
        have hpos : 0 < 2 ^ n := Nat.pow_pos (by omega)
        omega
      L_ideal := fun g f hf hdeg => ?_ }
  simp only [axs, List.mem_cons, List.mem_map] at hf
  rcases hf with rfl | ⟨i, _, rfl⟩
  · -- Case `f = parityPoly n`: `polyMul g (parityPoly n)` has degree `≤ n - 1`,
    -- which is only possible if `g = []` (since every term of `g · ∏ x_i` has degree `≥ n`).
    cases g with
    | nil =>
      simp only [polyMul, evalPoly]
      rw [signCubeSum_const]; simp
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
  · -- Case `f = boolAxiom n i`: `evalPoly (boolAxiom n i) x = 0` on all `x ∈ {-1, +1}^n`.
    apply signCubeSum_zero_of_all_zero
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

#print axioms nullstellensatz_soundness
#print axioms nullstellensatz_design_barrier
#print axioms parity_nullstellensatz_degree_lower_bound

end ComplexityTheory.NullstellensatzProofSystem
