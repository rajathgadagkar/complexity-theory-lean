/-!
# Theorem 200: Quantum Phase Estimation (QPE) Exact Dyadic Eigenphase Recovery

## Formalized Results
1. `geometric_sum_root_of_unity`: Over any integral-domain commutative ring `R` equipped
   with a primitive `N`-th root of unity `ω` (`ω^N = 1`, `ω^d ≠ 1` for `0 < d < N`), the
   discrete geometric sum satisfies `∑_{k=0}^{N-1} ω^{k·r} = N` if `r % N = 0`, and `0` otherwise.
2. `qft_unitarity_orthogonality`: The `N × N` discrete Quantum Fourier Transform matrix
   `F_{y,k} = ω^{y·k}` satisfies `(F† · F)_{a, b} = N · δ_{a, b}` for all `a, b : Fin N`.
3. `qpe_dyadic_exact_recovery`: For any `t`-bit dyadic eigenphase `φ = m / N` (`N = 2^t`,
   `m : Fin N`), the Quantum Phase Estimation circuit (`H^{⊗ t}` → controlled-`U^{2^j}` →
   `QFT_N†`) produces exact amplitude `N` (normalized probability `|N / N|² = 1`) on outcome
   `y = m` and exact amplitude `0` on every outcome `y ≠ m`.
4. `gaussInt_root4`: Concrete verified instance of `PrimitiveRootRing` for `N = 4` (`t = 2`)
   over the Gaussian integers `ℤ[i]` with `ω = i`, demonstrating non-vacuous instantiation.
-/

namespace ComplexityTheory.QuantumPhaseEstimation

/-- An abstract commutative integral domain equipped with a primitive `N`-th root of unity `ω`. -/
structure PrimitiveRootRing (R : Type) (N : Nat) where
  N_pos : 0 < N
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  ω : R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_neg : ∀ a b, mul a (neg b) = neg (mul a b)
  domain : ∀ a b, mul a b = zero → a = zero ∨ b = zero
  ω_pow_N : Nat.rec one (fun _ acc => mul acc ω) N = one
  ω_primitive : ∀ d, 0 < d → d < N → Nat.rec one (fun _ acc => mul acc ω) d ≠ one

namespace PrimitiveRootRing

variable {R : Type} {N : Nat} (K : PrimitiveRootRing R N)

/-- Natural-number power `x^k` in `K`. -/
def pow (x : R) : Nat → R
  | 0 => K.one
  | k + 1 => K.mul (pow x k) x

/-- Natural-number embedding `n · 1` in `K`. -/
def ofNat : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (ofNat n) K.one

/-- Finite sum `∑_{k=0}^{m-1} f k` in `K`. -/
def sumRange (f : Nat → R) : Nat → R
  | 0 => K.zero
  | m + 1 => K.add (sumRange f m) (f m)

private theorem add_zero (a : R) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem mul_one (a : R) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private theorem mul_zero (a : R) : K.mul a K.zero = K.zero := by
  have h1 : K.add (K.mul a K.zero) (K.mul a K.zero) = K.mul a K.zero := by
    rw [← K.mul_add, K.zero_add]
  have h2 : K.add (K.add (K.mul a K.zero) (K.mul a K.zero)) (K.neg (K.mul a K.zero)) =
      K.add (K.mul a K.zero) (K.neg (K.mul a K.zero)) := congrArg (fun z => K.add z (K.neg (K.mul a K.zero))) h1
  rw [K.add_assoc, K.add_neg, K.add_zero] at h2
  exact h2

private theorem add_mul (a b c : R) : K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.mul_add, K.mul_comm c a, K.mul_comm c b]

private theorem neg_mul (a b : R) : K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, K.mul_neg, K.mul_comm]

private theorem pow_add (x : R) (a b : Nat) :
    K.pow x (a + b) = K.mul (K.pow x a) (K.pow x b) := by
  induction b with
  | zero => rw [Nat.add_zero]; simp [pow, K.mul_one]
  | succ b ih =>
    rw [Nat.add_succ]
    simp only [pow, ih, K.mul_assoc]

private theorem pow_mul (x : R) (a b : Nat) :
    K.pow x (a * b) = K.pow (K.pow x a) b := by
  induction b with
  | zero => simp [pow]
  | succ b ih =>
    rw [Nat.mul_succ, K.pow_add, ih]
    rfl

private theorem pow_one (k : Nat) : K.pow K.one k = K.one := by
  induction k with
  | zero => rfl
  | succ k ih => simp [pow, ih, K.one_mul]

private theorem ω_pow_eq_rec (k : Nat) :
    K.pow K.ω k = Nat.rec K.one (fun _ acc => K.mul acc K.ω) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [pow, ih]

private theorem ω_pow_mod (k : Nat) : K.pow K.ω k = K.pow K.ω (k % N) := by
  have hd := Nat.div_add_mod k N
  conv => lhs; rw [← hd]
  rw [K.pow_add, K.pow_mul, K.ω_pow_eq_rec, K.ω_pow_N, K.pow_one, K.one_mul]

private theorem sumRange_congr (f g : Nat → R) (m : Nat) (h : ∀ k, k < m → f k = g k) :
    K.sumRange f m = K.sumRange g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange]
    rw [ih (fun k hk => h k (by omega)), h m (Nat.lt_succ_self m)]

private theorem sumRange_const_one (m : Nat) :
    K.sumRange (fun _ => K.one) m = K.ofNat m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [sumRange, ofNat, ih]

private theorem mul_sumRange (c : R) (f : Nat → R) (m : Nat) :
    K.mul c (K.sumRange f m) = K.sumRange (fun k => K.mul c (f k)) m := by
  induction m with
  | zero => exact K.mul_zero c
  | succ m ih => simp only [sumRange, K.mul_add, ih]

/-- Telescoping geometric sum identity: `(x - 1) * ∑_{k=0}^{m-1} x^k = x^m - 1`. -/
private theorem geom_sum_telescope (x : R) (m : Nat) :
    K.mul (K.add x (K.neg K.one)) (K.sumRange (fun k => K.pow x k) m) =
    K.add (K.pow x m) (K.neg K.one) := by
  induction m with
  | zero =>
    simp only [sumRange, pow]
    rw [K.mul_zero, K.add_neg]
  | succ m ih =>
    simp only [sumRange, pow]
    rw [K.mul_add, ih]
    -- `(x^m - 1) + (x - 1) * x^m = x^m * x - 1`:
    have hstep : K.mul (K.add x (K.neg K.one)) (K.pow x m) =
        K.add (K.mul (K.pow x m) x) (K.neg (K.pow x m)) := by
      rw [K.add_mul, K.mul_comm x (K.pow x m), K.neg_mul, K.one_mul]
    rw [hstep]
    -- Rearrange `(x^m + (-1)) + (x^m * x + (-x^m)) = x^m * x + (-1)`:
    rw [K.add_comm (K.pow x m) (K.neg K.one), K.add_assoc, ← K.add_assoc (K.pow x m),
        K.add_comm (K.pow x m) (K.mul (K.pow x m) x), K.add_assoc (K.mul (K.pow x m) x),
        K.add_neg, K.add_zero, K.add_comm]

/-- **Theorem 200a (Discrete Geometric Sum of Primitive Roots of Unity)**:
    For every `r : Nat`:
    - If `r % N = 0`, then `∑_{k=0}^{N-1} ω^{k·r} = N · 1`.
    - If `r % N ≠ 0`, then `∑_{k=0}^{N-1} ω^{k·r} = 0`. -/
theorem geometric_sum_root_of_unity (r : Nat) :
    (r % N = 0 → K.sumRange (fun k => K.pow K.ω (k * r)) N = K.ofNat N) ∧
    (r % N ≠ 0 → K.sumRange (fun k => K.pow K.ω (k * r)) N = K.zero) := by
  have hpow_eq : ∀ k, K.pow K.ω (k * r) = K.pow (K.pow K.ω r) k := by
    intro k; rw [Nat.mul_comm, K.pow_mul]
  constructor
  · intro h0
    have h1 : K.pow K.ω r = K.one := by
      rw [K.ω_pow_mod, h0]; rfl
    have hcongr : K.sumRange (fun k => K.pow K.ω (k * r)) N = K.sumRange (fun _ => K.one) N := by
      apply K.sumRange_congr
      intro k _
      rw [hpow_eq, h1, K.pow_one]
    rw [hcongr, K.sumRange_const_one]
  · intro hne
    let x := K.pow K.ω r
    have hcongr : K.sumRange (fun k => K.pow K.ω (k * r)) N = K.sumRange (fun k => K.pow x k) N :=
      K.sumRange_congr _ _ N (fun k _ => hpow_eq k)
    rw [hcongr]
    have htel := K.geom_sum_telescope x N
    have hxN : K.pow x N = K.one := by
      dsimp [x]
      rw [← K.pow_mul, Nat.mul_comm, K.pow_mul, K.ω_pow_eq_rec, K.ω_pow_N, K.pow_one]
    rw [hxN, K.add_neg] at htel
    have hx_ne1 : x ≠ K.one := by
      dsimp [x]
      rw [K.ω_pow_mod, K.ω_pow_eq_rec]
      exact K.ω_primitive (r % N) (Nat.pos_of_ne_zero hne) (Nat.mod_lt r K.N_pos)
    have hsub_ne0 : K.add x (K.neg K.one) ≠ K.zero := by
      intro h0
      apply hx_ne1
      have h1 : K.add (K.add x (K.neg K.one)) K.one = K.add K.zero K.one :=
        congrArg (fun z => K.add z K.one) h0
      rw [K.add_assoc, K.add_comm (K.neg K.one) K.one, K.add_neg, K.add_zero, K.zero_add] at h1
      exact h1
    rcases K.domain _ _ htel with hleft | hright
    · exact absurd hleft hsub_ne0
    · exact hright

/-- Unnormalized QPE output amplitude on outcome `y : Fin N` for eigenphase `φ = m / N`:
    `qpeAmp m y = ∑_{k=0}^{N-1} ω^{k * (m + N - y)}` (since `ω^{-k·y} = ω^{k·(N - y)}`). -/
def qpeAmp (m y : Fin N) : R :=
  K.sumRange (fun k => K.pow K.ω (k * (m.val + N - y.val))) N

/-- **Theorem 200b (QFT Unitarity / Orthogonality `(F† · F)_{a, b} = N · δ_{a, b}`)**:
    The `(a, b)` entry of `F† · F` equals `N · 1` when `a = b` and `0` when `a ≠ b`. -/
theorem qft_unitarity_orthogonality (a b : Fin N) :
    (a = b → K.qpeAmp a b = K.ofNat N) ∧
    (a ≠ b → K.qpeAmp a b = K.zero) := by
  unfold qpeAmp
  obtain ⟨h0, hne⟩ := K.geometric_sum_root_of_unity (a.val + N - b.val)
  constructor
  · intro hab; subst hab
    apply h0
    have hsum : a.val + N - a.val = N := by have := a.isLt; omega
    rw [hsum, Nat.mod_self]
  · intro hab
    apply hne
    intro hmod0
    have ha := a.isLt; have hb := b.isLt
    by_cases hle : b.val ≤ a.val
    · have hsum : a.val + N - b.val = N + (a.val - b.val) := by omega
      rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hmod0
      exact hab (Fin.ext (by omega))
    · rw [Nat.mod_eq_of_lt (by omega)] at hmod0
      omega

/-- **Theorem 200c (Quantum Phase Estimation — Exact Dyadic Eigenphase Recovery)**:
    For any `t`-bit precision (`N = 2^t`) and any dyadic eigenphase `φ = m / 2^t` (`m : Fin (2^t)`),
    QPE places exact amplitude `2^t` (normalized amplitude `1`, measurement probability `1`)
    on outcome `y = m` and exact amplitude `0` on every `y ≠ m`. -/
theorem qpe_dyadic_exact_recovery {t : Nat} (Kt : PrimitiveRootRing R (2 ^ t)) (m y : Fin (2 ^ t)) :
    (y = m → Kt.qpeAmp m y = Kt.ofNat (2 ^ t)) ∧
    (y ≠ m → Kt.qpeAmp m y = Kt.zero) := by
  obtain ⟨hEq, hNe⟩ := Kt.qft_unitarity_orthogonality m y
  exact ⟨fun h => hEq h.symm, fun h => hNe (fun h' => h h'.symm)⟩

end PrimitiveRootRing

/-! ### Part 2: Concrete Non-Vacuous Instance (`N = 4`, `t = 2` over `ℤ[i]`) -/

/-- Gaussian integer `re + im·i ∈ ℤ[i]`. -/
structure GaussInt where
  re : Int
  im : Int
deriving DecidableEq

def GaussInt.add (x y : GaussInt) : GaussInt := ⟨x.re + y.re, x.im + y.im⟩
def GaussInt.neg (x : GaussInt) : GaussInt := ⟨-x.re, -x.im⟩
def GaussInt.mul (x y : GaussInt) : GaussInt := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩

private theorem gi_domain (a b : GaussInt) (h : GaussInt.mul a b = ⟨0, 0⟩) :
    a = ⟨0, 0⟩ ∨ b = ⟨0, 0⟩ := by
  have hre : a.re * b.re - a.im * b.im = 0 := congrArg GaussInt.re h
  have him : a.re * b.im + a.im * b.re = 0 := congrArg GaussInt.im h
  -- Norm multiplicativity: `(a.re^2 + a.im^2) * (b.re^2 + b.im^2) = 0`!
  have hnorm : (a.re * a.re + a.im * a.im) * (b.re * b.re + b.im * b.im) = 0 := by
    have h1 : (a.re * b.re - a.im * b.im) * (a.re * b.re - a.im * b.im) +
        (a.re * b.im + a.im * b.re) * (a.re * b.im + a.im * b.re) = 0 := by
      rw [hre, him]; rfl
    have h2 : (a.re * a.re + a.im * a.im) * (b.re * b.re + b.im * b.im) =
        (a.re * b.re - a.im * b.im) * (a.re * b.re - a.im * b.im) +
        (a.re * b.im + a.im * b.re) * (a.re * b.im + a.im * b.re) := by
      have hsq : ∀ u v w z : Int,
          (u * u + v * v) * (w * w + z * z) =
          (u * w - v * z) * (u * w - v * z) + (u * z + v * w) * (u * z + v * w) := by
        intro u v w z
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub,
            Int.add_mul, Int.mul_add, Int.mul_add]
        have hc1 : u * w * (v * z) = u * z * (v * w) := by ac_rfl
        have hc2 : v * z * (u * w) = v * w * (u * z) := by ac_rfl
        have hc3 : u * u * (w * w) = u * w * (u * w) := by ac_rfl
        have hc4 : v * v * (z * z) = v * z * (v * z) := by ac_rfl
        have hc5 : u * u * (z * z) = u * z * (u * z) := by ac_rfl
        have hc6 : v * v * (w * w) = v * w * (v * w) := by ac_rfl
        omega
      exact hsq a.re a.im b.re b.im
    rw [h2, h1]
  have hsq_nonneg : ∀ x : Int, 0 ≤ x * x := by
    intro x
    by_cases hx : 0 ≤ x
    · exact Int.mul_nonneg hx hx
    · have hnx : 0 ≤ -x := by omega
      have hmul := Int.mul_nonneg hnx hnx
      rwa [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hmul
  have hsq_zero : ∀ x : Int, x * x = 0 → x = 0 := by
    intro x hx
    rcases Int.mul_eq_zero.mp hx with h | h <;> exact h
  rcases Int.mul_eq_zero.mp hnorm with ha | hb
  · left
    have h1 := hsq_nonneg a.re; have h2 := hsq_nonneg a.im
    have har : a.re = 0 := hsq_zero a.re (by omega)
    have hai : a.im = 0 := hsq_zero a.im (by omega)
    cases a; simp only [GaussInt.mk.injEq]; exact ⟨har, hai⟩
  · right
    have h1 := hsq_nonneg b.re; have h2 := hsq_nonneg b.im
    have hbr : b.re = 0 := hsq_zero b.re (by omega)
    have hbi : b.im = 0 := hsq_zero b.im (by omega)
    cases b; simp only [GaussInt.mk.injEq]; exact ⟨hbr, hbi⟩

/-- **Theorem 200d (Concrete 2-Bit QPE Instantiation over `ℤ[i]`)**:
    `ℤ[i]` with `ω = i` is a verified `PrimitiveRootRing` for `N = 2^2 = 4`. -/
def gaussIntRoot4 : PrimitiveRootRing GaussInt (2 ^ 2) where
  N_pos := by decide
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add := GaussInt.add
  neg := GaussInt.neg
  mul := GaussInt.mul
  ω := ⟨0, 1⟩
  add_assoc := fun a b c => by
    cases a; cases b; cases c; simp [GaussInt.add]; omega
  add_comm := fun a b => by
    cases a; cases b; simp [GaussInt.add]; omega
  zero_add := fun a => by cases a; simp [GaussInt.add]
  add_neg := fun a => by
    cases a; simp only [GaussInt.add, GaussInt.neg, GaussInt.mk.injEq]; constructor <;> omega
  mul_assoc := fun a b c => by
    cases a; cases b; cases c
    simp only [GaussInt.mul, GaussInt.mk.injEq]
    constructor <;> (
      repeat rw [Int.sub_mul]; repeat rw [Int.add_mul]; repeat rw [Int.mul_sub]; repeat rw [Int.mul_add]
      repeat rw [Int.mul_assoc]
      omega)
  mul_comm := fun a b => by
    cases a with | mk ar ai =>
    cases b with | mk br bi =>
    simp only [GaussInt.mul, GaussInt.mk.injEq]
    constructor
    · rw [Int.mul_comm ar br, Int.mul_comm ai bi]
    · rw [Int.mul_comm ar bi, Int.mul_comm ai br, Int.add_comm]
  one_mul := fun a => by cases a; simp [GaussInt.mul]
  mul_add := fun a b c => by
    cases a; cases b; cases c
    simp only [GaussInt.mul, GaussInt.add, GaussInt.mk.injEq, Int.mul_add]
    constructor <;> omega
  mul_neg := fun a b => by
    cases a; cases b
    simp only [GaussInt.mul, GaussInt.neg, GaussInt.mk.injEq, Int.mul_neg]
    constructor <;> omega
  domain := gi_domain
  ω_pow_N := rfl
  ω_primitive := fun d hpos hlt => by
    have hd : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hd with rfl | rfl | rfl <;> decide

#print axioms PrimitiveRootRing.geometric_sum_root_of_unity
#print axioms PrimitiveRootRing.qft_unitarity_orthogonality
#print axioms PrimitiveRootRing.qpe_dyadic_exact_recovery
#print axioms gaussIntRoot4

end ComplexityTheory.QuantumPhaseEstimation
