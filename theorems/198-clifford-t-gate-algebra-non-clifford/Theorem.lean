/-!
# Theorem 198: Clifford+T Gate Algebra over ℤ[ω] & Non-Cliffordness of the T Gate

## Formalized Results
1. `zomega_fundamental_relations`: Exact cyclotomic ring `ℤ[ω]` (`ω = e^{iπ/4}`, `ω⁴ = -1`),
   with exact `i = ω²` (`i² = -1`), `√2 = ω - ω³` (`(√2)² = 2`), and `ω · ω† = 1`.
2. `pauli_group_algebra`: Exact Pauli matrices `I, X, Y, Z` over `ℤ[ω]` satisfy
   `X² = Y² = Z² = I`, `X Y = i Z`, `Y Z = i X`, `Z X = i Y`.
3. `clifford_conjugation_closure`: The Clifford generators `S` (`S² = Z`) and scaled Hadamard
   `H₂ = 2H` (`H₂² = 4 I`) conjugate every Pauli into the Pauli group:
   `S X S† = Y`, `S Y S† = -X`, `S Z S† = Z`, `H₂ X H₂ = 4 Z`, `H₂ Z H₂ = 4 X`, `H₂ Y H₂ = -4 Y`.
4. `t_gate_square_eq_s`: `T² = S` and `T * T† = I`.
5. `t_gate_is_not_clifford`: `T X T†` is NOT equal to `c • P` for ANY scalar `c ∈ ℤ[ω]` and
   ANY Pauli matrix `P ∈ {I, X, Y, Z}` (proving `T` lies strictly outside the Clifford group!).
-/

namespace ComplexityTheory.CliffordTAlgebra

/-! ### Part 1: The Cyclotomic Ring `ℤ[ω]` (`ω = e^{iπ/4}`, `ω⁴ = -1`) -/

/-- Element `a + b·ω + c·ω² + d·ω³ ∈ ℤ[ω]` where `ω⁴ = -1`. -/
structure ZOmega where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq

def ZOmega.zero : ZOmega := ⟨0, 0, 0, 0⟩
def ZOmega.one : ZOmega := ⟨1, 0, 0, 0⟩
def ZOmega.ofInt (n : Int) : ZOmega := ⟨n, 0, 0, 0⟩
def ZOmega.ω : ZOmega := ⟨0, 1, 0, 0⟩
def ZOmega.i : ZOmega := ⟨0, 0, 1, 0⟩
def ZOmega.sqrt2 : ZOmega := ⟨0, 1, 0, -1⟩

def ZOmega.add (x y : ZOmega) : ZOmega :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩

def ZOmega.neg (x : ZOmega) : ZOmega :=
  ⟨-x.a, -x.b, -x.c, -x.d⟩

/-- Multiplication in `ℤ[ω]` using `ω⁴ = -1`, `ω⁵ = -ω`, `ω⁶ = -ω²`. -/
def ZOmega.mul (x y : ZOmega) : ZOmega :=
  ⟨x.a * y.a - x.b * y.d - x.c * y.c - x.d * y.b,
   x.a * y.b + x.b * y.a - x.c * y.d - x.d * y.c,
   x.a * y.c + x.b * y.b + x.c * y.a - x.d * y.d,
   x.a * y.d + x.b * y.c + x.c * y.b + x.d * y.a⟩

/-- Complex conjugation in `ℤ[ω]`: `conj(ω) = ω⁻¹ = -ω³`, `conj(ω²) = -ω²`, `conj(ω³) = -ω`. -/
def ZOmega.conj (x : ZOmega) : ZOmega :=
  ⟨x.a, -x.d, -x.c, -x.b⟩

instance : Add ZOmega := ⟨ZOmega.add⟩
instance : Neg ZOmega := ⟨ZOmega.neg⟩
instance : Mul ZOmega := ⟨ZOmega.mul⟩

/-- **Theorem 198a (Fundamental Relations in `ℤ[ω]`)**:
    `i² = -1`, `(√2)² = 2`, `ω⁴ = -1`, and `ω · conj(ω) = 1`. -/
theorem zomega_fundamental_relations :
    ZOmega.i * ZOmega.i = -ZOmega.one ∧
    ZOmega.sqrt2 * ZOmega.sqrt2 = ZOmega.ofInt 2 ∧
    (ZOmega.ω * ZOmega.ω) * (ZOmega.ω * ZOmega.ω) = -ZOmega.one ∧
    ZOmega.ω * ZOmega.conj ZOmega.ω = ZOmega.one := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ### Part 2: 2×2 Matrices over `ℤ[ω]` & Quantum Gates -/

/-- A 2×2 matrix over `ℤ[ω]`. -/
structure Mat2 where
  m00 : ZOmega
  m01 : ZOmega
  m10 : ZOmega
  m11 : ZOmega
deriving DecidableEq

def Mat2.mul (A B : Mat2) : Mat2 :=
  ⟨A.m00 * B.m00 + A.m01 * B.m10, A.m00 * B.m01 + A.m01 * B.m11,
   A.m10 * B.m00 + A.m11 * B.m10, A.m10 * B.m01 + A.m11 * B.m11⟩

def Mat2.smul (s : ZOmega) (A : Mat2) : Mat2 :=
  ⟨s * A.m00, s * A.m01, s * A.m10, s * A.m11⟩

def Mat2.dag (A : Mat2) : Mat2 :=
  ⟨A.m00.conj, A.m10.conj, A.m01.conj, A.m11.conj⟩

instance : Mul Mat2 := ⟨Mat2.mul⟩

/-- Pauli matrices `I, X, Y, Z`. -/
def gateI : Mat2 := ⟨ZOmega.one, ZOmega.zero, ZOmega.zero, ZOmega.one⟩
def gateX : Mat2 := ⟨ZOmega.zero, ZOmega.one, ZOmega.one, ZOmega.zero⟩
def gateY : Mat2 := ⟨ZOmega.zero, -ZOmega.i, ZOmega.i, ZOmega.zero⟩
def gateZ : Mat2 := ⟨ZOmega.one, ZOmega.zero, ZOmega.zero, -ZOmega.one⟩

/-- Clifford generators `S` and scaled Hadamard `H₂ = 2H = [[√2, √2], [√2, -√2]]`, plus `T` gate. -/
def gateS : Mat2 := ⟨ZOmega.one, ZOmega.zero, ZOmega.zero, ZOmega.i⟩
def gateH2 : Mat2 := ⟨ZOmega.sqrt2, ZOmega.sqrt2, ZOmega.sqrt2, -ZOmega.sqrt2⟩
def gateT : Mat2 := ⟨ZOmega.one, ZOmega.zero, ZOmega.zero, ZOmega.ω⟩

/-- **Theorem 198b (Pauli Group Algebra)**:
    `X² = Y² = Z² = I`, `X Y = i Z`, `Y Z = i X`, `Z X = i Y`. -/
theorem pauli_group_algebra :
    gateX * gateX = gateI ∧
    gateY * gateY = gateI ∧
    gateZ * gateZ = gateI ∧
    gateX * gateY = Mat2.smul ZOmega.i gateZ ∧
    gateY * gateZ = Mat2.smul ZOmega.i gateX ∧
    gateZ * gateX = Mat2.smul ZOmega.i gateY := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Theorem 198c (Clifford Group Conjugation Closure)**:
    `S` and `H` (represented integrally as `H₂ = 2H`) are unitary (`S S† = I`, `H₂ H₂† = 4 I`)
    and conjugate every Pauli matrix into the Pauli group. -/
theorem clifford_conjugation_closure :
    gateS * gateS.dag = gateI ∧
    gateS * gateS = gateZ ∧
    gateS * gateX * gateS.dag = gateY ∧
    gateS * gateY * gateS.dag = Mat2.smul (-ZOmega.one) gateX ∧
    gateS * gateZ * gateS.dag = gateZ ∧
    gateH2 * gateH2.dag = Mat2.smul (ZOmega.ofInt 4) gateI ∧
    gateH2 * gateX * gateH2.dag = Mat2.smul (ZOmega.ofInt 4) gateZ ∧
    gateH2 * gateZ * gateH2.dag = Mat2.smul (ZOmega.ofInt 4) gateX ∧
    gateH2 * gateY * gateH2.dag = Mat2.smul (ZOmega.ofInt (-4)) gateY := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Theorem 198d (T Gate Unitarity & Relation `T² = S`)**: -/
theorem t_gate_relations :
    gateT * gateT.dag = gateI ∧
    gateT * gateT = gateS := by
  exact ⟨rfl, rfl⟩

/-- **Theorem 198e (Non-Cliffordness of the T Gate)**:
    `T X T†` is NOT equal to `c • P` for ANY scalar `c : ZOmega` and ANY Pauli matrix
    `P ∈ {I, X, Y, Z}`. In particular, `T` does not normalize the Pauli group and lies strictly
    outside the Clifford group! -/
private theorem zo_mul_def (x y : ZOmega) : x * y = ZOmega.mul x y := rfl
private theorem zo_neg_def (x : ZOmega) : -x = ZOmega.neg x := rfl

theorem t_gate_is_not_clifford (c : ZOmega) :
    gateT * gateX * gateT.dag ≠ Mat2.smul c gateI ∧
    gateT * gateX * gateT.dag ≠ Mat2.smul c gateX ∧
    gateT * gateX * gateT.dag ≠ Mat2.smul c gateY ∧
    gateT * gateX * gateT.dag ≠ Mat2.smul c gateZ := by
  have hLHS : gateT * gateX * gateT.dag =
      ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, -1⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩ := rfl
  rw [hLHS]
  cases c with
  | mk ca cb cc cd =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      have h01 := congrArg (fun M => M.m01.d) h
      simp only [Mat2.smul, gateI, ZOmega.zero, zo_mul_def, ZOmega.mul] at h01
      omega
    · intro h
      have h01_b := congrArg (fun M => M.m01.b) h
      have h10_b := congrArg (fun M => M.m10.b) h
      simp only [Mat2.smul, gateX, ZOmega.one, zo_mul_def, ZOmega.mul] at h01_b h10_b
      omega
    · intro h
      have h01_d := congrArg (fun M => M.m01.d) h
      have h10_d := congrArg (fun M => M.m10.d) h
      simp only [Mat2.smul, gateY, ZOmega.i, zo_mul_def, zo_neg_def, ZOmega.mul, ZOmega.neg] at h01_d h10_d
      omega
    · intro h
      have h01 := congrArg (fun M => M.m01.d) h
      simp only [Mat2.smul, gateZ, ZOmega.zero, zo_mul_def, ZOmega.mul] at h01
      omega

#print axioms zomega_fundamental_relations
#print axioms pauli_group_algebra
#print axioms clifford_conjugation_closure
#print axioms t_gate_relations
#print axioms t_gate_is_not_clifford

end ComplexityTheory.CliffordTAlgebra
