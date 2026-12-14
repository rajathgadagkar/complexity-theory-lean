/-!
# Theorem 174: Shor's Order-Finding-to-Factoring Reduction & QFT Interference Core

In 1994, Peter Shor proved that integer factorization reduces in probabilistic polynomial
time to quantum order finding (period finding via the Quantum Fourier Transform):
1. **Order-to-Factoring Reduction (`shor_nontrivial_factor`)**: Given `N ≥ 2` and a
   square root `x = a^{r/2}` of `1 (mod N)` (i.e., `N ∣ x² - 1`, or equivalently
   `N ∣ (x - 1)(x + 1)` with `x ≥ 1`) that is **nontrivial** (`¬ (N ∣ x - 1)` and
   `¬ (N ∣ x + 1)`), `Nat.gcd (x - 1) N` is a **strict nontrivial factor** of `N`
   (`1 < gcd(x - 1, N) < N` and `gcd(x - 1, N) ∣ N`), and similarly for `gcd(x + 1, N)`.
2. **Concrete Shor Instance (`shor_factor_15`)**: Verified factoring of `N = 15` via
   `a = 7, r = 4, x = 7² = 49` yielding `gcd(48, 15) = 3` and `gcd(50, 15) = 5`.
3. **QFT Periodic Interference Core (`qft_constructive_interference`, `qft_destructive_interference`)**:
   In any commutative ring (modeled over an abstract ring `(R, +, *, 0, 1)` with an
   `M`-th root of unity `ω^M = 1`), the QFT geometric sum `∑_{j=0}^{M-1} ω^{j · k}`
   satisfies exact constructive interference (`= M · 1`) when `ω^k = 1`, and exact
   destructive cancellation (`(ω^k - 1) · ∑_{j=0}^{M-1} ω^{j · k} = 0`) for all `k`.
-/

namespace ComplexityTheory.ShorOrderFindingCore

/-! ### Part 1: Shor's Order-to-Factoring Reduction -/

/-- Euclid's lemma helper in pure Lean 4: if `d ∣ a * b` and `Nat.gcd d a = 1`, then `d ∣ b`. -/
theorem dvd_of_dvd_mul_of_coprime {d a b : Nat} (h : d ∣ a * b) (hcop : Nat.gcd d a = 1) :
    d ∣ b := by
  have h1 : d ∣ Nat.gcd (d * b) (a * b) := Nat.dvd_gcd (Nat.dvd_mul_right d b) h
  rw [Nat.gcd_mul_right, hcop, Nat.one_mul] at h1
  exact h1

/-- If `N ∣ u * v` and `¬ (N ∣ u)` and `¬ (N ∣ v)`, then `1 < Nat.gcd u N < N`
    and `Nat.gcd u N ∣ N`. -/
theorem nontrivial_gcd_of_dvd_mul {N u v : Nat}
    (hdvd : N ∣ u * v) (hnu : ¬ N ∣ u) (hnv : ¬ N ∣ v) :
    1 < Nat.gcd u N ∧ Nat.gcd u N < N ∧ Nat.gcd u N ∣ N := by
  have hNpos : 0 < N := by
    by_cases h0 : N = 0
    · subst h0
      have hmul : u * v = 0 := Nat.zero_dvd.mp hdvd
      rcases Nat.mul_eq_zero.mp hmul with rfl | rfl
      · exact absurd (Nat.dvd_refl 0) hnu
      · exact absurd (Nat.dvd_refl 0) hnv
    · omega
  have hg_dvd_N : Nat.gcd u N ∣ N := Nat.gcd_dvd_right u N
  have hg_dvd_u : Nat.gcd u N ∣ u := Nat.gcd_dvd_left u N
  have hg_le : Nat.gcd u N ≤ N := Nat.le_of_dvd hNpos hg_dvd_N
  have hg_ne_N : Nat.gcd u N ≠ N := by
    intro heq
    rw [heq] at hg_dvd_u
    exact hnu hg_dvd_u
  have hg_ne_0 : Nat.gcd u N ≠ 0 := by
    intro h0
    have := Nat.eq_zero_of_zero_dvd (h0 ▸ hg_dvd_N)
    omega
  have hg_ne_1 : Nat.gcd u N ≠ 1 := by
    intro h1
    have hcop : Nat.gcd N u = 1 := by rw [Nat.gcd_comm]; exact h1
    exact hnv (dvd_of_dvd_mul_of_coprime hdvd hcop)
  exact ⟨by omega, by omega, hg_dvd_N⟩

/-- **Theorem 1 (Shor's Order-to-Factoring Reduction, 1994)**:
    Let `N ≥ 2`, `a : Nat`, and `k : Nat` (so `r = 2 * k` is even) satisfy:
    - `a ^ (2 * k) % N = 1` (equivalently `N ∣ (a^k)² - 1`),
    - `a ^ k % N ≠ 1` (i.e. `¬ N ∣ (a^k - 1)` when `a^k ≥ 1`),
    - `(a ^ k + 1) % N ≠ 0` (i.e. `¬ N ∣ (a^k + 1)`).
    Then BOTH `Nat.gcd (a^k - 1) N` and `Nat.gcd (a^k + 1) N` are strict nontrivial
    factors of `N`. -/
theorem shor_nontrivial_factor {N a k : Nat} (hN : 2 ≤ N)
    (hPow : a ^ (2 * k) % N = 1)
    (hNot1 : a ^ k % N ≠ 1)
    (hNotNeg1 : (a ^ k + 1) % N ≠ 0) :
    (1 < Nat.gcd (a ^ k - 1) N ∧ Nat.gcd (a ^ k - 1) N < N ∧ Nat.gcd (a ^ k - 1) N ∣ N) ∧
    (1 < Nat.gcd (a ^ k + 1) N ∧ Nat.gcd (a ^ k + 1) N < N ∧ Nat.gcd (a ^ k + 1) N ∣ N) := by
  let x := a ^ k
  have hxpos : 1 ≤ x := by
    by_cases hx0 : x = 0
    · have h2k : a ^ (2 * k) = x * x := by
        rw [Nat.two_mul, Nat.pow_add]
      rw [h2k, hx0] at hPow; simp at hPow
    · omega
  have hsq : x * x = a ^ (2 * k) := by rw [Nat.two_mul, Nat.pow_add]
  have hfact : (x - 1) * (x + 1) = x * x - 1 := by
    cases hx : x with
    | zero => omega
    | succ y =>
      simp only [Nat.add_sub_cancel]
      rw [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
      omega
  have hdvd : N ∣ (x - 1) * (x + 1) := by
    rw [hfact, hsq]
    have hdiv := Nat.div_add_mod (a ^ (2 * k)) N
    rw [hPow] at hdiv
    refine ⟨a ^ (2 * k) / N, ?_⟩
    omega
  have hnu : ¬ N ∣ (x - 1) := by
    rintro ⟨q, hq⟩
    have hx_eq : x = N * q + 1 := by omega
    have hmod : x % N = 1 := by
      rw [hx_eq, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    exact hNot1 hmod
  have hnv : ¬ N ∣ (x + 1) := by
    intro hd
    exact hNotNeg1 (Nat.mod_eq_zero_of_dvd hd)
  have h1 := nontrivial_gcd_of_dvd_mul hdvd hnu hnv
  have hdvd' : N ∣ (x + 1) * (x - 1) := by rw [Nat.mul_comm]; exact hdvd
  have h2 := nontrivial_gcd_of_dvd_mul hdvd' hnv hnu
  exact ⟨h1, h2⟩

/-- **Concrete Shor Verification (`N = 15, a = 7, r = 4`)**:
    `7^4 ≡ 1 (mod 15)`, `7^2 = 49`, extracting `gcd(48, 15) = 3` and `gcd(50, 15) = 5`. -/
theorem shor_factor_15 :
    Nat.gcd (7 ^ 2 - 1) 15 = 3 ∧ Nat.gcd (7 ^ 2 + 1) 15 = 5 ∧ 3 * 5 = 15 := by
  decide

/-! ### Part 2: Quantum Fourier Transform Periodic Interference Core -/

/-- Minimal commutative ring with `0, 1, +, -, *` for exact QFT geometric sum identities. -/
structure CommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_one : ∀ a, mul a one = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

namespace CommRing

variable {R : Type} (ring : CommRing R)

def pow (ring : CommRing R) (a : R) : Nat → R
  | 0 => ring.one
  | n + 1 => ring.mul a (pow ring a n)

def natMul (ring : CommRing R) (n : Nat) (a : R) : R :=
  match n with
  | 0 => ring.zero
  | n + 1 => ring.add a (natMul ring n a)

/-- QFT geometric sum `∑_{j=0}^{M-1} r^j`. -/
def geomSum (ring : CommRing R) (r : R) : Nat → R
  | 0 => ring.zero
  | M + 1 => ring.add (geomSum ring r M) (pow ring r M)

theorem pow_add (a : R) (m n : Nat) :
    ring.pow a (m + n) = ring.mul (ring.pow a m) (ring.pow a n) := by
  induction m with
  | zero =>
    rw [Nat.zero_add]; simp only [pow]
    rw [ring.mul_comm, ring.mul_one]
  | succ m ih =>
    rw [Nat.succ_add]; simp only [pow, ih, ring.mul_assoc]

theorem pow_mul (a : R) (m n : Nat) :
    ring.pow a (m * n) = ring.pow (ring.pow a m) n := by
  induction n with
  | zero => simp [pow]
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm, ring.pow_add, ih]
    simp only [pow]

theorem zero_add (a : R) : ring.add ring.zero a = a := by
  rw [ring.add_comm, ring.add_zero]

theorem mul_zero (a : R) : ring.mul a ring.zero = ring.zero := by
  have h1 : ring.add (ring.mul a ring.zero) (ring.mul a ring.zero) = ring.mul a ring.zero := by
    rw [← ring.mul_add, ring.add_zero]
  have h2 := congrArg (fun u => ring.add u (ring.neg (ring.mul a ring.zero))) h1
  rw [ring.add_assoc, ring.add_neg, ring.add_zero] at h2
  exact h2

theorem mul_neg (a b : R) : ring.mul a (ring.neg b) = ring.neg (ring.mul a b) := by
  have h1 : ring.add (ring.mul a b) (ring.mul a (ring.neg b)) = ring.zero := by
    rw [← ring.mul_add, ring.add_neg, ring.mul_zero]
  have h2 := congrArg (fun u => ring.add (ring.neg (ring.mul a b)) u) h1
  rw [← ring.add_assoc, ring.add_comm (ring.neg (ring.mul a b)) (ring.mul a b),
      ring.add_neg, ring.zero_add, ring.add_zero] at h2
  exact h2

/-- **Geometric Telescoping Identity**:
    `(r - 1) · ∑_{j=0}^{M-1} r^j = r^M - 1`. -/
theorem geomSum_telescope (r : R) : ∀ M : Nat,
    ring.mul (ring.add r (ring.neg ring.one)) (ring.geomSum r M) =
    ring.add (ring.pow r M) (ring.neg ring.one)
  | 0 => by
    simp only [geomSum, pow, ring.mul_zero, ring.add_neg]
  | M + 1 => by
    simp only [geomSum, ring.mul_add, geomSum_telescope r M]
    have hterm : ring.mul (ring.add r (ring.neg ring.one)) (ring.pow r M) =
        ring.add (ring.pow r (M + 1)) (ring.neg (ring.pow r M)) := by
      rw [ring.mul_comm, ring.mul_add, ring.mul_comm (ring.pow r M) r,
          ring.mul_neg, ring.mul_one]
      rfl
    rw [hterm]
    -- `(r^M - 1) + (r^{M+1} - r^M) = r^{M+1} - 1`
    calc ring.add (ring.add (ring.pow r M) (ring.neg ring.one))
                  (ring.add (ring.pow r (M + 1)) (ring.neg (ring.pow r M)))
        = ring.add (ring.pow r (M + 1))
                   (ring.add (ring.neg ring.one) (ring.add (ring.pow r M) (ring.neg (ring.pow r M)))) := by
          rw [ring.add_comm (ring.pow r M) (ring.neg ring.one),
              ring.add_assoc (ring.neg ring.one),
              ring.add_comm (ring.pow r M) (ring.add (ring.pow r (M + 1)) (ring.neg (ring.pow r M))),
              ring.add_assoc (ring.pow r (M + 1)),
              ring.add_comm (ring.neg (ring.pow r M)) (ring.pow r M),
              ← ring.add_assoc (ring.neg ring.one),
              ring.add_comm (ring.neg ring.one) (ring.pow r (M + 1)),
              ring.add_assoc]
      _ = ring.add (ring.pow r (M + 1)) (ring.neg ring.one) := by
          rw [ring.add_neg, ring.add_zero]

/-- **Theorem 2a (QFT Constructive Interference)**:
    When `ω^k = 1`, the QFT amplitude sum `∑_{j=0}^{M-1} (ω^k)^j` equals `M · 1`. -/
theorem qft_constructive_interference (ω : R) (k M : Nat) (hPeak : ring.pow ω k = ring.one) :
    ring.geomSum (ring.pow ω k) M = ring.natMul M ring.one := by
  rw [hPeak]
  induction M with
  | zero => rfl
  | succ M ih =>
    have hpow1 : ring.pow ring.one M = ring.one := by
      clear ih
      induction M with
      | zero => rfl
      | succ m ihm => simp only [pow, ihm, ring.mul_one]
    simp only [geomSum, natMul, ih, hpow1]
    rw [ring.add_comm]

/-- **Theorem 2b (QFT Destructive Interference)**:
    For any `M`-th root of unity (`ω^M = 1`) and any frequency `k`,
    `(ω^k - 1) · ∑_{j=0}^{M-1} (ω^k)^j = 0` (so in any integral domain, `ω^k ≠ 1 ⟹ sum = 0`). -/
theorem qft_destructive_interference (ω : R) (k M : Nat) (hRoot : ring.pow ω M = ring.one) :
    ring.mul (ring.add (ring.pow ω k) (ring.neg ring.one)) (ring.geomSum (ring.pow ω k) M) =
    ring.zero := by
  rw [ring.geomSum_telescope]
  rw [← ring.pow_mul, Nat.mul_comm k M, ring.pow_mul, hRoot]
  have hpow1 : ring.pow ring.one k = ring.one := by
    induction k with
    | zero => rfl
    | succ j ihj => simp only [pow, ihj, ring.mul_one]
  rw [hpow1, ring.add_neg]

end CommRing

#print axioms shor_nontrivial_factor
#print axioms shor_factor_15
#print axioms CommRing.qft_constructive_interference
#print axioms CommRing.qft_destructive_interference

end ComplexityTheory.ShorOrderFindingCore
