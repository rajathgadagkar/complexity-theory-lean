/-!
# Theorem 162: Ben-Or–Cleve Algebraic Formulas via 3×3 Iterated Matrix Products

In 1992, Michael Ben-Or and Richard Cleve proved that every arithmetic formula of depth
`d` over any ring can be computed using only 3 registers — equivalently, as an iterated
product of at most `4^d` elementary `3 × 3` matrices. This is the algebraic analogue of
Barrington's Theorem and places arithmetic `NC¹` inside constant-width algebraic
branching programs (3-ABP).

We formalize the complete Ben-Or–Cleve theorem constructively over `Int` in pure Lean 4:
1. `commutator_identity`: For distinct indices `i, k, j : Fin 3`,
   `E(i, k, a) · E(k, j, b) · E(i, k, -a) · E(k, j, -b) = E(i, j, a * b)`.
2. `ben_or_cleve_correct`: For every arithmetic formula `φ : ArithForm n`, distinct
   `i, j : Fin 3`, and sign `s : Int`, `matProd (compile φ i j s x) = elemMat i j (s * φ.eval x)`.
3. `ben_or_cleve_length`: `(compile φ i j s x).length ≤ 4 ^ φ.depth`.
-/

namespace ComplexityTheory.BenOrCleve

/-- `3 × 3` integer matrices. -/
abbrev Mat3 := Fin 3 → Fin 3 → Int

/-- `3 × 3` identity matrix. -/
def matId : Mat3 := fun i j => if i = j then 1 else 0

/-- `3 × 3` matrix multiplication. -/
def matMul (A B : Mat3) : Mat3 :=
  fun i j =>
    A i ⟨0, by omega⟩ * B ⟨0, by omega⟩ j +
    A i ⟨1, by omega⟩ * B ⟨1, by omega⟩ j +
    A i ⟨2, by omega⟩ * B ⟨2, by omega⟩ j

/-- Elementary shear matrix `E(p, q, v) = I + v · e_{p, q}` (for `p ≠ q`). -/
def elemMat (p q : Fin 3) (v : Int) : Mat3 :=
  fun i j => (if i = j then 1 else 0) + (if i = p ∧ j = q then v else 0)

/-- Iterated product of a list of `3 × 3` matrices. -/
def matProd : List Mat3 → Mat3
  | [] => matId
  | M :: Ms => matMul M (matProd Ms)

theorem matMul_id_left (A : Mat3) : matMul matId A = A := by
  funext i j
  match i with
  | ⟨0, _⟩ => simp [matMul, matId]
  | ⟨1, _⟩ => simp [matMul, matId]
  | ⟨2, _⟩ => simp [matMul, matId]

theorem matMul_id_right (A : Mat3) : matMul A matId = A := by
  funext i j
  match j with
  | ⟨0, _⟩ => simp [matMul, matId]
  | ⟨1, _⟩ => simp [matMul, matId]
  | ⟨2, _⟩ => simp [matMul, matId]

theorem matMul_assoc (A B C : Mat3) : matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
  omega

theorem matProd_append (L₁ L₂ : List Mat3) :
    matProd (L₁ ++ L₂) = matMul (matProd L₁) (matProd L₂) := by
  induction L₁ with
  | nil => simp [matProd, matMul_id_left]
  | cons M Ms ih => simp [matProd, ih, matMul_assoc]

/-- Helper: third distinct index in `Fin 3` given `p ≠ q`. -/
def thirdIdx (p q : Fin 3) : Fin 3 :=
  if p.val ≠ 0 ∧ q.val ≠ 0 then ⟨0, by omega⟩
  else if p.val ≠ 1 ∧ q.val ≠ 1 then ⟨1, by omega⟩
  else ⟨2, by omega⟩

theorem thirdIdx_ne_left {p q : Fin 3} (h : p ≠ q) : thirdIdx p q ≠ p := by
  intro heq
  have hv := congrArg Fin.val heq
  have hpq : p.val ≠ q.val := fun e => h (Fin.ext e)
  unfold thirdIdx at hv
  split at hv
  · simp at hv; omega
  · split at hv
    · simp at hv; omega
    · simp at hv; omega

theorem thirdIdx_ne_right {p q : Fin 3} (h : p ≠ q) : thirdIdx p q ≠ q := by
  intro heq
  have hv := congrArg Fin.val heq
  have hpq : p.val ≠ q.val := fun e => h (Fin.ext e)
  unfold thirdIdx at hv
  split at hv
  · simp at hv; omega
  · split at hv
    · simp at hv; omega
    · simp at hv; omega

/-- Helper: multiply `elemMat p q v` on the left by any matrix `A`. -/
theorem matMul_elemMat_left (p q : Fin 3) (v : Int) (A : Mat3) (i j : Fin 3) :
    matMul (elemMat p q v) A i j = A i j + (if i = p then v * A q j else 0) := by
  by_cases hip : i = p
  · subst hip
    simp only [matMul, elemMat, ↓reduceIte]
    match i, q with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
      simp [Int.add_mul]; try omega
  · simp only [matMul, elemMat, hip, false_and, ↓reduceIte, Int.add_zero]
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp

/-- **Additive Shear Identity**: `E(p, q, a) · E(p, q, b) = E(p, q, a + b)` for `p ≠ q`. -/
theorem elemMat_add {p q : Fin 3} (hpq : p ≠ q) (a b : Int) :
    matMul (elemMat p q a) (elemMat p q b) = elemMat p q (a + b) := by
  funext i j
  simp only [matMul_elemMat_left, elemMat]
  have hqp : q ≠ p := hpq.symm
  by_cases hip : i = p
  · subst hip
    by_cases hjq : j = q
    · subst hjq; simp [hpq, hqp]; omega
    · have hqj : q ≠ j := fun h => hjq h.symm
      simp [hjq, hqj, hqp]
  · simp [hip]

/-- **Ben-Or–Cleve Commutator Identity**:
    For pairwise distinct `p, k, q : Fin 3` and any `a, b : Int`,
    `E(p, k, a) · E(k, q, b) · E(p, k, -a) · E(k, q, -b) = E(p, q, a * b)`. -/
theorem commutator_identity {p k q : Fin 3}
    (hpk : p ≠ k) (hkq : k ≠ q) (hpq : p ≠ q) (a b : Int) :
    matMul (matMul (matMul (elemMat p k a) (elemMat k q b)) (elemMat p k (-a)))
           (elemMat k q (-b)) = elemMat p q (a * b) := by
  rw [matMul_assoc, matMul_assoc]
  funext i j
  simp only [matMul_elemMat_left, elemMat]
  have hkp : k ≠ p := hpk.symm
  have hqk : q ≠ k := hkq.symm
  have hqp : q ≠ p := hpq.symm
  by_cases hip : i = p
  · subst hip
    by_cases hjq : j = q
    · subst hjq
      simp only [hpk, hkp, hkq, hqk, hpq, hqp, ↓reduceIte, and_self, false_and,
                 Int.add_zero, Int.zero_add, Int.mul_one, Int.mul_add, Int.mul_neg, Int.neg_mul]
      omega
    · by_cases hjk : j = k
      · subst hjk
        simp only [hpk, hkp, hkq, hqk, hqp, ↓reduceIte, and_self, and_false,
                   Int.add_zero, Int.zero_add, Int.mul_zero, Int.mul_one]
        omega
      · have hkj : k ≠ j := fun h => hjk h.symm
        have hqj : q ≠ j := fun h => hjq h.symm
        simp only [hpk, hkp, hqk, hqp, hjq, hkj, hqj, ↓reduceIte, and_false,
                   Int.add_zero, Int.mul_zero]
  · by_cases hik : i = k
    · subst hik
      by_cases hjq : j = q
      · subst hjq
        simp only [hkp, hkq, hqk, hqp, ↓reduceIte, and_self, false_and,
                   Int.add_zero, Int.zero_add, Int.mul_one]
        omega
      · have hqj : q ≠ j := fun h => hjq h.symm
        simp only [hkp, hqk, hqp, hjq, hqj, ↓reduceIte, and_false,
                   Int.add_zero, Int.mul_zero]
    · simp only [hip, hik, ↓reduceIte, false_and, Int.add_zero]

/-! ### Arithmetic Formulas & Ben-Or–Cleve Compilation -/

/-- Arithmetic formulas over `n` integer variables with constants, addition, and multiplication. -/
inductive ArithForm (n : Nat) where
  | var (idx : Fin n)
  | const (c : Int)
  | add (l r : ArithForm n)
  | mul (l r : ArithForm n)

/-- Evaluate an arithmetic formula at `x : Fin n → Int`. -/
def ArithForm.eval {n : Nat} (x : Fin n → Int) : ArithForm n → Int
  | .var idx => x idx
  | .const c => c
  | .add l r => l.eval x + r.eval x
  | .mul l r => l.eval x * r.eval x

/-- Depth of an arithmetic formula. -/
def ArithForm.depth {n : Nat} : ArithForm n → Nat
  | .var _ => 0
  | .const _ => 0
  | .add l r => 1 + max l.depth r.depth
  | .mul l r => 1 + max l.depth r.depth

/-- Compile `φ` into a sequence of elementary `3 × 3` matrices computing
    `E(p, q, s * φ.eval x)` (assuming `p ≠ q`). -/
def compile {n : Nat} (x : Fin n → Int) :
    ArithForm n → Fin 3 → Fin 3 → Int → List Mat3
  | .var idx, p, q, s => [elemMat p q (s * x idx)]
  | .const c, p, q, s => [elemMat p q (s * c)]
  | .add l r, p, q, s =>
    compile x l p q s ++ compile x r p q s
  | .mul l r, p, q, s =>
    let k := thirdIdx p q
    compile x l p k s ++ compile x r k q 1 ++
    compile x l p k (-s) ++ compile x r k q (-1)

/-- **Ben-Or–Cleve Correctness Theorem (1992)**:
    For every arithmetic formula `φ`, distinct `p ≠ q : Fin 3`, and scale `s : Int`,
    the iterated product of `compile x φ p q s` equals `I + (s * φ.eval x) · e_{p, q}`. -/
theorem ben_or_cleve_correct {n : Nat} (x : Fin n → Int) :
    ∀ (φ : ArithForm n) (p q : Fin 3), p ≠ q → ∀ (s : Int),
      matProd (compile x φ p q s) = elemMat p q (s * φ.eval x)
  | .var idx, p, q, _, s => by
    simp [compile, matProd, matMul_id_right, ArithForm.eval]
  | .const c, p, q, _, s => by
    simp [compile, matProd, matMul_id_right, ArithForm.eval]
  | .add l r, p, q, hpq, s => by
    simp only [compile, matProd_append, ArithForm.eval]
    rw [ben_or_cleve_correct x l p q hpq s,
        ben_or_cleve_correct x r p q hpq s,
        elemMat_add hpq, Int.mul_add]
  | .mul l r, p, q, hpq, s => by
    simp only [compile, matProd_append, ArithForm.eval]
    let k := thirdIdx p q
    have hpk : p ≠ k := (thirdIdx_ne_left hpq).symm
    have hkq : k ≠ q := thirdIdx_ne_right hpq
    rw [ben_or_cleve_correct x l p k hpk s,
        ben_or_cleve_correct x r k q hkq 1,
        ben_or_cleve_correct x l p k hpk (-s),
        ben_or_cleve_correct x r k q hkq (-1)]
    have h1 : (-s) * l.eval x = -(s * l.eval x) := Int.neg_mul s (l.eval x)
    have h2 : (1 : Int) * r.eval x = r.eval x := Int.one_mul _
    have h3 : (-1 : Int) * r.eval x = -r.eval x := by rw [Int.neg_mul, Int.one_mul]
    rw [h1, h2, h3, commutator_identity hpk hkq hpq (s * l.eval x) (r.eval x), Int.mul_assoc]

/-- **Ben-Or–Cleve Length Bound (`≤ 4^d`)**:
    Compiling a depth-`d` arithmetic formula produces at most `4^d` elementary `3 × 3` matrices. -/
theorem ben_or_cleve_length {n : Nat} (x : Fin n → Int) :
    ∀ (φ : ArithForm n) (p q : Fin 3) (s : Int),
      (compile x φ p q s).length ≤ 4 ^ φ.depth
  | .var _, _, _, _ => by simp [compile, ArithForm.depth]
  | .const _, _, _, _ => by simp [compile, ArithForm.depth]
  | .add l r, p, q, s => by
    simp only [compile, List.length_append, ArithForm.depth]
    have hl := ben_or_cleve_length x l p q s
    have hr := ben_or_cleve_length x r p q s
    have hml : 4 ^ l.depth ≤ 4 ^ max l.depth r.depth :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
    have hmr : 4 ^ r.depth ≤ 4 ^ max l.depth r.depth :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
    have hpow : 4 ^ (1 + max l.depth r.depth) = 4 * 4 ^ max l.depth r.depth := by
      rw [Nat.add_comm, Nat.pow_succ]; omega
    omega
  | .mul l r, p, q, s => by
    simp only [compile, List.length_append, ArithForm.depth]
    have hl1 := ben_or_cleve_length x l p (thirdIdx p q) s
    have hr1 := ben_or_cleve_length x r (thirdIdx p q) q 1
    have hl2 := ben_or_cleve_length x l p (thirdIdx p q) (-s)
    have hr2 := ben_or_cleve_length x r (thirdIdx p q) q (-1)
    have hml : 4 ^ l.depth ≤ 4 ^ max l.depth r.depth :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
    have hmr : 4 ^ r.depth ≤ 4 ^ max l.depth r.depth :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
    have hpow : 4 ^ (1 + max l.depth r.depth) = 4 * 4 ^ max l.depth r.depth := by
      rw [Nat.add_comm, Nat.pow_succ]; omega
    omega

#print axioms commutator_identity
#print axioms ben_or_cleve_correct
#print axioms ben_or_cleve_length

end ComplexityTheory.BenOrCleve
