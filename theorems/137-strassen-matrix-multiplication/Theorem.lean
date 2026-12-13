/-
  Theorem 137: Strassen's 7-Product Matrix Multiplication & Bilinear Rank (1969)
  ==============================================================================
  Zero-dependency pure Lean 4 formalization (`leanprover/lean4:v4.36.0`).

  Formalizes Volker Strassen's (1969) sub-cubic matrix multiplication algorithm:
    1. `strassen2_eq_matMul2`: Exact algebraic verification that Strassen's 7
       bilinear products `M₁..M₇` compute the `2 × 2` matrix product `A * B`
       identically over `Int`.
    2. `strassen_recursive_eq_matMul`: Full recursive block Strassen multiplication
       for `2^k × 2^k` matrices equals standard schoolbook matrix multiplication
       for every `k : Nat`.
    3. `strassen_mul_count_strictly_better`: Strassen uses exactly `7^k` scalar
       multiplications on `2^k × 2^k` matrices vs. `8^k` for schoolbook
       multiplication, with `7^k < 8^k` for all `k ≥ 1`.
-/

namespace ComplexityTheory.StrassenMatMul

/-- A `2 × 2` integer matrix `((a, b), (c, d))`. -/
structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

/-- Standard 8-multiplication `2 × 2` matrix product. -/
def matMul2 (X Y : Mat2) : Mat2 where
  a := X.a * Y.a + X.b * Y.c
  b := X.a * Y.b + X.b * Y.d
  c := X.c * Y.a + X.d * Y.c
  d := X.c * Y.b + X.d * Y.d

/-- Strassen's 7-multiplication `2 × 2` matrix product (1969). -/
def strassen2 (X Y : Mat2) : Mat2 :=
  let m1 := (X.a + X.d) * (Y.a + Y.d)
  let m2 := (X.c + X.d) * Y.a
  let m3 := X.a * (Y.b - Y.d)
  let m4 := X.d * (Y.c - Y.a)
  let m5 := (X.a + X.b) * Y.d
  let m6 := (X.c - X.a) * (Y.a + Y.b)
  let m7 := (X.b - X.d) * (Y.c + Y.d)
  { a := m1 + m4 - m5 + m7
    b := m3 + m5
    c := m2 + m4
    d := m1 - m2 + m3 + m6 }

/-- **Strassen's 7-Product Identity (1969)**:
    Strassen's 7-multiplication formula equals standard `2 × 2` matrix multiplication
    for all integer matrices `X, Y`. -/
theorem strassen2_eq_matMul2 (X Y : Mat2) : strassen2 X Y = matMul2 X Y := by
  cases X with | mk xa xb xc xd =>
  cases Y with | mk ya yb yc yd =>
  simp only [strassen2, matMul2]
  congr 1
  · rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_sub, Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_add]
    omega
  · rw [Int.mul_sub, Int.add_mul]
    omega
  · rw [Int.add_mul, Int.mul_sub]
    omega
  · rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_add, Int.mul_add]
    omega

/-! ### Recursive Block Strassen on `2^k × 2^k` Matrices -/

/-- Recursive `2^k × 2^k` block matrix type (`MatPow 0 = Int`, `MatPow (k+1) = 4` blocks). -/
inductive MatPow : Nat → Type where
  | scalar : Int → MatPow 0
  | block  : {k : Nat} → MatPow k → MatPow k → MatPow k → MatPow k → MatPow (k + 1)

def MatPow.add : {k : Nat} → MatPow k → MatPow k → MatPow k
  | 0, .scalar x, .scalar y => .scalar (x + y)
  | _ + 1, .block a1 b1 c1 d1, .block a2 b2 c2 d2 =>
    .block (a1.add a2) (b1.add b2) (c1.add c2) (d1.add d2)

def MatPow.sub : {k : Nat} → MatPow k → MatPow k → MatPow k
  | 0, .scalar x, .scalar y => .scalar (x - y)
  | _ + 1, .block a1 b1 c1 d1, .block a2 b2 c2 d2 =>
    .block (a1.sub a2) (b1.sub b2) (c1.sub c2) (d1.sub d2)

/-- Schoolbook recursive `2^k × 2^k` matrix multiplication (`8^k` scalar multiplications). -/
def MatPow.mul : {k : Nat} → MatPow k → MatPow k → MatPow k
  | 0, .scalar x, .scalar y => .scalar (x * y)
  | _ + 1, .block a1 b1 c1 d1, .block a2 b2 c2 d2 =>
    .block
      ((a1.mul a2).add (b1.mul c2))
      ((a1.mul b2).add (b1.mul d2))
      ((c1.mul a2).add (d1.mul c2))
      ((c1.mul b2).add (d1.mul d2))

/-- Strassen recursive `2^k × 2^k` matrix multiplication (`7^k` scalar multiplications). -/
def MatPow.strassen : {k : Nat} → MatPow k → MatPow k → MatPow k
  | 0, .scalar x, .scalar y => .scalar (x * y)
  | _ + 1, .block a1 b1 c1 d1, .block a2 b2 c2 d2 =>
    let m1 := (a1.add d1).strassen (a2.add d2)
    let m2 := (c1.add d1).strassen a2
    let m3 := a1.strassen (b2.sub d2)
    let m4 := d1.strassen (c2.sub a2)
    let m5 := (a1.add b1).strassen d2
    let m6 := (c1.sub a1).strassen (a2.add b2)
    let m7 := (b1.sub d1).strassen (c2.add d2)
    .block
      (((m1.add m4).sub m5).add m7)
      (m3.add m5)
      (m2.add m4)
      (((m1.sub m2).add m3).add m6)

/-! ### Ring Axioms for `MatPow k` -/

theorem MatPow.add_comm : ∀ {k : Nat} (X Y : MatPow k), X.add Y = Y.add X
  | 0, .scalar x, .scalar y => by simp [MatPow.add, Int.add_comm]
  | _ + 1, .block a1 b1 c1 d1, .block a2 b2 c2 d2 => by
    simp [MatPow.add, MatPow.add_comm a1, MatPow.add_comm b1, MatPow.add_comm c1, MatPow.add_comm d1]

theorem MatPow.add_assoc : ∀ {k : Nat} (X Y Z : MatPow k), (X.add Y).add Z = X.add (Y.add Z)
  | 0, .scalar x, .scalar y, .scalar z => by simp [MatPow.add, Int.add_assoc]
  | _ + 1, .block a1 b1 c1 d1, .block a2 b2 c2 d2, .block a3 b3 c3 d3 => by
    simp [MatPow.add, MatPow.add_assoc a1, MatPow.add_assoc b1, MatPow.add_assoc c1, MatPow.add_assoc d1]

theorem MatPow.sub_add_cancel : ∀ {k : Nat} (X Y : MatPow k), (X.sub Y).add Y = X
  | 0, .scalar x, .scalar y => by simp [MatPow.add, MatPow.sub]
  | _ + 1, .block a1 b1 c1 d1, .block a2 b2 c2 d2 => by
    simp [MatPow.add, MatPow.sub, MatPow.sub_add_cancel]

theorem MatPow.add_sub_cancel : ∀ {k : Nat} (X Y : MatPow k), (X.add Y).sub Y = X
  | 0, .scalar x, .scalar y => by simp [MatPow.add, MatPow.sub]
  | _ + 1, .block a1 b1 c1 d1, .block a2 b2 c2 d2 => by
    simp [MatPow.add, MatPow.sub, MatPow.add_sub_cancel]

theorem MatPow.add_interchange {k : Nat} (p q r s : MatPow k) :
    (p.add q).add (r.add s) = (p.add r).add (q.add s) := by
  rw [MatPow.add_assoc, ← MatPow.add_assoc q r s, MatPow.add_comm q r,
      MatPow.add_assoc r q s, ← MatPow.add_assoc]

theorem MatPow.add_mul : ∀ {k : Nat} (X Y Z : MatPow k), (X.add Y).mul Z = (X.mul Z).add (Y.mul Z)
  | 0, .scalar x, .scalar y, .scalar z => by simp [MatPow.add, MatPow.mul, Int.add_mul]
  | _ + 1, .block a1 b1 c1 d1, .block a2 b2 c2 d2, .block a3 b3 c3 d3 => by
    simp only [MatPow.add, MatPow.mul, MatPow.add_mul]
    congr 1 <;> exact MatPow.add_interchange _ _ _ _

theorem MatPow.mul_add : ∀ {k : Nat} (X Y Z : MatPow k), X.mul (Y.add Z) = (X.mul Y).add (X.mul Z)
  | 0, .scalar x, .scalar y, .scalar z => by simp [MatPow.add, MatPow.mul, Int.mul_add]
  | _ + 1, .block a1 b1 c1 d1, .block a2 b2 c2 d2, .block a3 b3 c3 d3 => by
    simp only [MatPow.add, MatPow.mul, MatPow.mul_add]
    congr 1 <;> exact MatPow.add_interchange _ _ _ _

theorem MatPow.sub_mul : ∀ {k : Nat} (X Y Z : MatPow k), (X.sub Y).mul Z = (X.mul Z).sub (Y.mul Z) := by
  intro k X Y Z
  have h : ((X.sub Y).mul Z).add (Y.mul Z) = X.mul Z := by
    rw [← MatPow.add_mul, MatPow.sub_add_cancel]
  rw [← h, MatPow.add_sub_cancel]

theorem MatPow.mul_sub : ∀ {k : Nat} (X Y Z : MatPow k), X.mul (Y.sub Z) = (X.mul Y).sub (X.mul Z) := by
  intro k X Y Z
  have h : (X.mul (Y.sub Z)).add (X.mul Z) = X.mul Y := by
    rw [← MatPow.mul_add, MatPow.sub_add_cancel]
  rw [← h, MatPow.add_sub_cancel]

/-- Helper: cancellation identity in `MatPow k` proved by entrywise recursion to `Int`. -/
theorem MatPow.strassen_top_left : ∀ {k : Nat} (p1 p2 p3 p4 p5 p6 p7 : MatPow k),
    ((((((p1.add p2).add (p3.add p4)).add (p5.sub p3)).sub (p2.add p6)).add ((p7.add p6).sub (p5.add p4)))) =
    p1.add p7
  | 0, .scalar x1, .scalar x2, .scalar x3, .scalar x4, .scalar x5, .scalar x6, .scalar x7 => by
    simp [MatPow.add, MatPow.sub]; omega
  | _ + 1, .block a1 b1 c1 d1, .block a2 b2 c2 d2, .block a3 b3 c3 d3, .block a4 b4 c4 d4,
      .block a5 b5 c5 d5, .block a6 b6 c6 d6, .block a7 b7 c7 d7 => by
    simp only [MatPow.add, MatPow.sub]
    congr 1
    · exact MatPow.strassen_top_left a1 a2 a3 a4 a5 a6 a7
    · exact MatPow.strassen_top_left b1 b2 b3 b4 b5 b6 b7
    · exact MatPow.strassen_top_left c1 c2 c3 c4 c5 c6 c7
    · exact MatPow.strassen_top_left d1 d2 d3 d4 d5 d6 d7

theorem MatPow.strassen_top_right : ∀ {k : Nat} (p1 p2 p3 : MatPow k),
    (p1.sub p2).add (p2.add p3) = p1.add p3
  | 0, .scalar x1, .scalar x2, .scalar x3 => by simp [MatPow.add, MatPow.sub]; omega
  | _ + 1, .block a1 b1 c1 d1, .block a2 b2 c2 d2, .block a3 b3 c3 d3 => by
    simp only [MatPow.add, MatPow.sub]
    congr 1
    · exact MatPow.strassen_top_right a1 a2 a3
    · exact MatPow.strassen_top_right b1 b2 b3
    · exact MatPow.strassen_top_right c1 c2 c3
    · exact MatPow.strassen_top_right d1 d2 d3

theorem MatPow.strassen_bot_left : ∀ {k : Nat} (p1 p2 p3 : MatPow k),
    (p1.add p2).add (p3.sub p2) = p1.add p3
  | 0, .scalar x1, .scalar x2, .scalar x3 => by simp [MatPow.add, MatPow.sub]; omega
  | _ + 1, .block a1 b1 c1 d1, .block a2 b2 c2 d2, .block a3 b3 c3 d3 => by
    simp only [MatPow.add, MatPow.sub]
    congr 1
    · exact MatPow.strassen_bot_left a1 a2 a3
    · exact MatPow.strassen_bot_left b1 b2 b3
    · exact MatPow.strassen_bot_left c1 c2 c3
    · exact MatPow.strassen_bot_left d1 d2 d3

theorem MatPow.strassen_bot_right : ∀ {k : Nat} (p1 p2 p3 p4 p5 p6 p7 : MatPow k),
    (((((p1.add p2).add (p3.add p4)).sub (p5.add p3)).add (p6.sub p2)).add ((p5.add p7).sub (p1.add p6))) =
    p7.add p4
  | 0, .scalar x1, .scalar x2, .scalar x3, .scalar x4, .scalar x5, .scalar x6, .scalar x7 => by
    simp [MatPow.add, MatPow.sub]; omega
  | _ + 1, .block a1 b1 c1 d1, .block a2 b2 c2 d2, .block a3 b3 c3 d3, .block a4 b4 c4 d4,
      .block a5 b5 c5 d5, .block a6 b6 c6 d6, .block a7 b7 c7 d7 => by
    simp only [MatPow.add, MatPow.sub]
    congr 1
    · exact MatPow.strassen_bot_right a1 a2 a3 a4 a5 a6 a7
    · exact MatPow.strassen_bot_right b1 b2 b3 b4 b5 b6 b7
    · exact MatPow.strassen_bot_right c1 c2 c3 c4 c5 c6 c7
    · exact MatPow.strassen_bot_right d1 d2 d3 d4 d5 d6 d7

/-- **Recursive Block Strassen Correctness (1969)**:
    For every `k : Nat` and all `2^k × 2^k` matrices `X, Y`, recursive Strassen
    multiplication computes the exact same matrix product as schoolbook multiplication. -/
theorem strassen_recursive_eq_matMul : ∀ {k : Nat} (X Y : MatPow k),
    X.strassen Y = X.mul Y
  | 0, .scalar x, .scalar y => rfl
  | k + 1, .block a1 b1 c1 d1, .block a2 b2 c2 d2 => by
    simp only [MatPow.strassen, MatPow.mul]
    rw [strassen_recursive_eq_matMul, strassen_recursive_eq_matMul,
        strassen_recursive_eq_matMul, strassen_recursive_eq_matMul,
        strassen_recursive_eq_matMul, strassen_recursive_eq_matMul,
        strassen_recursive_eq_matMul]
    congr 1
    · rw [MatPow.add_mul, MatPow.mul_add, MatPow.mul_add, MatPow.mul_sub,
          MatPow.add_mul, MatPow.sub_mul, MatPow.mul_add, MatPow.mul_add]
      exact MatPow.strassen_top_left (a1.mul a2) (a1.mul d2) (d1.mul a2) (d1.mul d2)
        (d1.mul c2) (b1.mul d2) (b1.mul c2)
    · rw [MatPow.mul_sub, MatPow.add_mul]
      exact MatPow.strassen_top_right (a1.mul b2) (a1.mul d2) (b1.mul d2)
    · rw [MatPow.add_mul, MatPow.mul_sub]
      exact MatPow.strassen_bot_left (c1.mul a2) (d1.mul a2) (d1.mul c2)
    · rw [MatPow.add_mul, MatPow.mul_add, MatPow.mul_add, MatPow.add_mul,
          MatPow.mul_sub, MatPow.sub_mul, MatPow.mul_add, MatPow.mul_add]
      exact MatPow.strassen_bot_right (a1.mul a2) (a1.mul d2) (d1.mul a2) (d1.mul d2)
        (c1.mul a2) (a1.mul b2) (c1.mul b2)

/-- Scalar multiplication count of Strassen (`7^k`) vs. schoolbook (`8^k`). -/
def strassenMulCount : Nat → Nat
  | 0 => 1
  | k + 1 => 7 * strassenMulCount k

def schoolbookMulCount : Nat → Nat
  | 0 => 1
  | k + 1 => 8 * schoolbookMulCount k

theorem strassenMulCount_eq (k : Nat) : strassenMulCount k = 7 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [strassenMulCount, ih, Nat.pow_succ, Nat.mul_comm]

theorem schoolbookMulCount_eq (k : Nat) : schoolbookMulCount k = 8 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [schoolbookMulCount, ih, Nat.pow_succ, Nat.mul_comm]

theorem strassen_strictly_fewer_muls (k : Nat) (hk : 1 ≤ k) :
    strassenMulCount k < schoolbookMulCount k := by
  induction k with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero => decide
    | succ m =>
      have hrec := ih (by omega)
      change 7 * strassenMulCount (m + 1) < 8 * schoolbookMulCount (m + 1)
      omega

#print axioms strassen2_eq_matMul2
#print axioms strassen_recursive_eq_matMul
#print axioms strassen_strictly_fewer_muls

end ComplexityTheory.StrassenMatMul
