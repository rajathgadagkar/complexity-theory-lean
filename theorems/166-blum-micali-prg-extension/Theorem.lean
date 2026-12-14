/-!
# Theorem 166: Blum–Micali PRG Length Extension via Hybrid Argument

In 1984, Manuel Blum and Silvio Micali (and Andrew Yao, 1982) proved that any
1-bit-stretching pseudorandom generator `G : S → S × Bool` can be iterated `m` times
to stretch a single seed into `m` pseudorandom bits with only a linear `m · ε` loss in
distinguishing advantage.

We formalize the complete hybrid argument constructively in pure Lean 4 (cleared-integer
form over finite seed spaces `Fin N` and Boolean output cubes `Fin m → Bool`):
1. `hybrid_zero_eq_prg` & `hybrid_m_eq_uniform`: The extreme hybrids `H_0` and `H_m`
   match the `m`-bit iterated PRG distribution and the uniform distribution on `{0,1}^m`.
2. `hybrid_step_eq_onebit_dist`: For every step `k < m`, the distinguishing gap
   `H_k - H_{k+1}` equals the distinguishing advantage of an explicit 1-bit distinguisher
   `stepDist D k` against the single-step PRG `G`.
3. `blum_micali_prg_extension`: If every 1-bit distinguisher has advantage at most `ε`
   against `G`, then every `m`-bit distinguisher `D` has advantage at most `m * ε`
   between the `m`-bit Blum–Micali generator and the uniform distribution.
-/

namespace ComplexityTheory.BlumMicaliPRG

/-- Sum of `f : Fin k → Int`. -/
def finSum : {k : Nat} → (Fin k → Int) → Int
  | 0, _ => 0
  | k + 1, f =>
    f ⟨0, Nat.zero_lt_succ k⟩ +
    finSum (fun i : Fin k => f ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)

theorem finSum_congr {k : Nat} (f g : Fin k → Int) (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [finSum]; rw [h]; congr 1; exact ih _ _ (fun i => h _)

theorem finSum_add {k : Nat} (f g : Fin k → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [finSum]; rw [ih]; omega

theorem finSum_sub {k : Nat} (f g : Fin k → Int) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [finSum]; rw [ih]; omega

theorem finSum_const (k : Nat) (c : Int) : finSum (fun _ : Fin k => c) = (k : Int) * c := by
  induction k with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

theorem finSum_const_mul {k : Nat} (c : Int) (f : Fin k → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction k with
  | zero => simp [finSum]
  | succ k ih => simp only [finSum, ih, Int.mul_add]

theorem finSum_swap {a b : Nat} (f : Fin a → Fin b → Int) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction a with
  | zero =>
    simp only [finSum]
    clear f
    induction b with
    | zero => rfl
    | succ b ihb => simp only [finSum]; rw [← ihb]; omega
  | succ a iha =>
    simp only [finSum]
    rw [iha (fun i j => f ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩ j), ← finSum_add]

/-- Sum of `g : (Fin m → Bool) → Int` over `{0, 1}^m`. -/
def cubeSum : {m : Nat} → ((Fin m → Bool) → Int) → Int
  | 0, g => g (fun i => Fin.elim0 i)
  | m + 1, g =>
    cubeSum (fun r : Fin m → Bool =>
      g (fun i => match i with | ⟨0, _⟩ => false | ⟨j + 1, hj⟩ => r ⟨j, Nat.lt_of_succ_lt_succ hj⟩)) +
    cubeSum (fun r : Fin m → Bool =>
      g (fun i => match i with | ⟨0, _⟩ => true | ⟨j + 1, hj⟩ => r ⟨j, Nat.lt_of_succ_lt_succ hj⟩))

theorem cubeSum_const : ∀ (m : Nat) (c : Int),
    cubeSum (fun _ : Fin m → Bool => c) = (2 ^ m : Nat) * c
  | 0, c => by simp [cubeSum]
  | m + 1, c => by
    simp only [cubeSum, cubeSum_const m c, Nat.pow_succ, Int.natCast_mul]
    have h2 : ((2 : Nat) : Int) = 2 := rfl
    rw [h2, Int.mul_assoc, Int.mul_comm 2 c, ← Int.mul_assoc]; omega

theorem cubeSum_add : ∀ {m : Nat} (f g : (Fin m → Bool) → Int),
    cubeSum (fun r => f r + g r) = cubeSum f + cubeSum g
  | 0, _, _ => rfl
  | m + 1, f, g => by simp only [cubeSum]; rw [cubeSum_add, cubeSum_add]; omega

theorem cubeSum_const_mul : ∀ {m : Nat} (c : Int) (f : (Fin m → Bool) → Int),
    cubeSum (fun r => c * f r) = c * cubeSum f
  | 0, _, _ => rfl
  | m + 1, c, f => by simp only [cubeSum]; rw [cubeSum_const_mul, cubeSum_const_mul, Int.mul_add]

theorem cubeSum_finSum_swap {m N : Nat} (f : (Fin m → Bool) → Fin N → Int) :
    cubeSum (fun r => finSum (fun s => f r s)) = finSum (fun s => cubeSum (fun r => f r s)) := by
  induction m with
  | zero => simp [cubeSum]
  | succ m ih =>
    simp only [cubeSum]
    rw [ih, ih, ← finSum_add]

/-- Indicator `true ↦ 1, false ↦ 0`. -/
def b2i (b : Bool) : Int := if b then 1 else 0

/-- Iterated Blum–Micali PRG: given 1-bit generator `G : Fin N → Fin N × Bool`,
    produce `m` pseudorandom bits from seed `s : Fin N`. -/
def bmStretch {N : Nat} (G : Fin N → Fin N × Bool) : (m : Nat) → Fin N → (Fin m → Bool)
  | 0, _ => fun i => Fin.elim0 i
  | m + 1, s =>
    let (s', b) := G s
    fun i => match i with
      | ⟨0, _⟩ => b
      | ⟨j + 1, hj⟩ => bmStretch G m s' ⟨j, Nat.lt_of_succ_lt_succ hj⟩

/-- Splice a `k`-bit prefix `u` with an `(m - k)`-bit suffix `v` into `Fin m → Bool`. -/
def splice {m k : Nat} (hk : k ≤ m) (u : Fin k → Bool) (v : Fin (m - k) → Bool) : Fin m → Bool :=
  fun i =>
    if h : i.val < k then u ⟨i.val, h⟩
    else v ⟨i.val - k, by omega⟩

/-- Hybrid `k` (`0 ≤ k ≤ m`): unnormalized sum over `u ∈ {0,1}^k`, `s ∈ Fin N`, scaled by `2^(m - k)`
    so all hybrids share the common denominator `N * 2^m`. -/
def hybridSum {N m : Nat} (G : Fin N → Fin N × Bool) (D : (Fin m → Bool) → Bool)
    (k : Nat) (hk : k ≤ m) : Int :=
  (2 ^ (m - k) : Nat) *
    cubeSum (fun u : Fin k → Bool =>
      finSum (fun s : Fin N =>
        b2i (D (splice hk u (bmStretch G (m - k) s)))))

/-- **Endpoint 0**: `H_0` equals `2^m` times the PRG acceptance count over `Fin N`. -/
theorem hybrid_zero_eq_prg {N m : Nat} (G : Fin N → Fin N × Bool) (D : (Fin m → Bool) → Bool) :
    hybridSum G D 0 (Nat.zero_le m) =
    (2 ^ m : Nat) * finSum (fun s : Fin N => b2i (D (bmStretch G m s))) := by
  have hsp : ∀ v : Fin m → Bool, splice (Nat.zero_le m) (fun i => Fin.elim0 i) v = v := by
    intro v; funext i; simp [splice]
  simp only [hybridSum, Nat.sub_zero, cubeSum, hsp]

/-- **Endpoint `m`**: `H_m` equals `N` times the uniform acceptance count over `{0, 1}^m`. -/
theorem hybrid_m_eq_uniform {N m : Nat} (G : Fin N → Fin N × Bool) (D : (Fin m → Bool) → Bool) :
    hybridSum G D m (Nat.le_refl m) =
    (N : Int) * cubeSum (fun u : Fin m → Bool => b2i (D u)) := by
  simp only [hybridSum, Nat.sub_self, Nat.pow_zero]
  have h1 : ((1 : Nat) : Int) = 1 := rfl
  rw [h1, Int.one_mul]
  have hinner : ∀ u : Fin m → Bool,
      finSum (fun s : Fin N => b2i (D (splice (Nat.le_refl m) u (bmStretch G (m - m) s)))) =
      (N : Int) * b2i (D u) := by
    intro u
    have hconst : (fun s : Fin N => b2i (D (splice (Nat.le_refl m) u (bmStretch G (m - m) s)))) =
        (fun _ => b2i (D u)) := by
      funext s; congr 1; congr 1; funext i; simp [splice, i.isLt]
    rw [hconst, finSum_const]
  have hfun : (fun u : Fin m → Bool =>
      finSum (fun s : Fin N => b2i (D (splice (Nat.le_refl m) u (bmStretch G (m - m) s))))) =
      (fun u : Fin m → Bool => (N : Int) * b2i (D u)) := by
    funext u; exact hinner u
  rw [hfun, cubeSum_const_mul]

/-- A 1-bit distinguisher against `G : Fin N → Fin N × Bool` takes `(s', b) : Fin N × Bool`
    and outputs an integer weight in `[0, 1]` (or `Bool`). Here we use a Boolean distinguisher
    family `A : (Fin k → Bool) → Fin N → Bool → Bool` averaged over `u ∈ {0,1}^k`. -/
def oneBitAdvantage {N : Nat} (G : Fin N → Fin N × Bool)
    (A : Fin N → Bool → Bool) : Int :=
  2 * finSum (fun s : Fin N => b2i (A (G s).1 (G s).2)) -
  (finSum (fun s : Fin N => b2i (A s false)) + finSum (fun s : Fin N => b2i (A s true)))

/-- Explicit 1-bit distinguisher for hybrid step `k < m` and fixed prefix `u : Fin k → Bool`. -/
def stepDist {N m k : Nat} (hk : k + 1 ≤ m) (G : Fin N → Fin N × Bool)
    (D : (Fin m → Bool) → Bool) (u : Fin k → Bool) : Fin N → Bool → Bool :=
  fun s' b =>
    D (splice hk
        (fun i : Fin (k + 1) =>
          if h : i.val < k then u ⟨i.val, h⟩ else b)
        (bmStretch G (m - (k + 1)) s'))

/-- Helper: `splice` with `k` and `bmStretch (m - k) s` matches `stepDist` at `(G s).1, (G s).2`. -/
theorem splice_step_eq {N m k : Nat} (hk : k + 1 ≤ m) (G : Fin N → Fin N × Bool)
    (u : Fin k → Bool) (s : Fin N) :
    splice (Nat.le_of_succ_le hk) u (bmStretch G (m - k) s) =
    splice hk
      (fun i : Fin (k + 1) => if h : i.val < k then u ⟨i.val, h⟩ else (G s).2)
      (bmStretch G (m - (k + 1)) (G s).1) := by
  funext i
  have hmk : m - k = (m - (k + 1)) + 1 := by omega
  simp only [splice]
  by_cases hlt : i.val < k
  · have hlt1 : i.val < k + 1 := by omega
    simp [hlt, hlt1]
  · by_cases heq : i.val = k
    · have hlt1 : i.val < k + 1 := by omega
      simp only [hlt, ↓reduceDIte, hlt1]
      -- LHS: `bmStretch G (m - k) s ⟨i.val - k, _⟩` with `i.val - k = 0`
      generalize hpf : (⟨i.val - k, _⟩ : Fin (m - k)) = idx
      have hidx0 : idx.val = 0 := by have := congrArg Fin.val hpf; simp at this; omega
      clear hpf
      revert idx
      rw [hmk]
      intro idx hidx0
      cases idx with
      | mk iv hiv =>
        simp at hidx0; subst hidx0
        simp [bmStretch]
    · have hge1 : ¬ i.val < k + 1 := by omega
      simp only [hlt, hge1, ↓reduceDIte]
      generalize hpf : (⟨i.val - k, _⟩ : Fin (m - k)) = idx
      have hidx : idx.val = (i.val - (k + 1)) + 1 := by have := congrArg Fin.val hpf; simp at this; omega
      clear hpf
      revert idx
      rw [hmk]
      intro idx hidx
      cases idx with
      | mk iv hiv =>
        simp at hidx
        cases iv with
        | zero => omega
        | succ j =>
          have hj : j = i.val - (k + 1) := by omega
          subst hj
          simp [bmStretch]

theorem cubeSum_succ {m : Nat} (f : (Fin (m + 1) → Bool) → Int) :
    cubeSum f =
    cubeSum (fun r : Fin m → Bool =>
      f (fun i => match i with | ⟨0, _⟩ => false | ⟨j + 1, hj⟩ => r ⟨j, Nat.lt_of_succ_lt_succ hj⟩)) +
    cubeSum (fun r : Fin m → Bool =>
      f (fun i => match i with | ⟨0, _⟩ => true | ⟨j + 1, hj⟩ => r ⟨j, Nat.lt_of_succ_lt_succ hj⟩)) := rfl

/-- Helper: splitting `cubeSum` over `Fin (k + 1) → Bool` on the LAST coordinate `k`. -/
theorem cubeSum_split_last {k : Nat} (f : (Fin (k + 1) → Bool) → Int) :
    cubeSum f =
    cubeSum (fun u : Fin k → Bool =>
      f (fun i => if h : i.val < k then u ⟨i.val, h⟩ else false)) +
    cubeSum (fun u : Fin k → Bool =>
      f (fun i => if h : i.val < k then u ⟨i.val, h⟩ else true)) := by
  induction k with
  | zero =>
    simp only [cubeSum]
    congr 1
    · congr 1; funext i; cases i with | mk iv hiv => cases iv with | zero => simp | succ _ => omega
    · congr 1; funext i; cases i with | mk iv hiv => cases iv with | zero => simp | succ _ => omega
  | succ k ih =>
    rw [cubeSum_succ f, ih, ih]
    rw [cubeSum_succ (fun u : Fin (k + 1) → Bool => f (fun i => if h : i.val < k + 1 then u ⟨i.val, h⟩ else false))]
    rw [cubeSum_succ (fun u : Fin (k + 1) → Bool => f (fun i => if h : i.val < k + 1 then u ⟨i.val, h⟩ else true))]
    have hrearr : ∀ a b c d a' b' c' d' : Int,
        a = a' → b = b' → c = c' → d = d' → (a + b) + (c + d) = (a' + c') + (b' + d') := by
      intros; omega
    apply hrearr <;> (
      congr 1; funext u; congr 1; funext i
      cases i with
      | mk iv hiv =>
        cases iv with
        | zero => simp
        | succ j =>
          by_cases hjk : j < k
          · have h1 : j + 1 < k + 1 := by omega
            simp [hjk, h1]
          · have h1 : ¬ j + 1 < k + 1 := by omega
            simp [hjk, h1])

/-- **Hybrid Step Reduction (`H_k - H_{k+1}` = averaged 1-bit advantage)**:
    The exact difference between consecutive hybrids `k` and `k + 1` equals
    `2^(m - (k + 1))` times the sum over prefixes `u ∈ {0,1}^k` of `oneBitAdvantage G (stepDist ...)`. -/
theorem hybrid_step_eq_onebit_dist {N m k : Nat} (hk : k + 1 ≤ m)
    (G : Fin N → Fin N × Bool) (D : (Fin m → Bool) → Bool) :
    hybridSum G D k (Nat.le_of_succ_le hk) - hybridSum G D (k + 1) hk =
    (2 ^ (m - (k + 1)) : Nat) *
      cubeSum (fun u : Fin k → Bool => oneBitAdvantage G (stepDist hk G D u)) := by
  simp only [hybridSum]
  have hmk : m - k = (m - (k + 1)) + 1 := by omega
  have hpow : ((2 ^ (m - k) : Nat) : Int) = ((2 ^ (m - (k + 1)) : Nat) : Int) * 2 := by
    rw [hmk, Nat.pow_succ, Int.natCast_mul]; rfl
  rw [hpow, Int.mul_assoc, ← Int.mul_sub]
  congr 1
  rw [← cubeSum_const_mul]
  rw [cubeSum_split_last, ← cubeSum_add]
  have hsub : ∀ (a b : (Fin k → Bool) → Int),
      cubeSum a - cubeSum b = cubeSum (fun u => a u - b u) := by
    intro a b
    have := cubeSum_add (fun u => a u - b u) b
    have hsimp : (fun u => a u - b u + b u) = a := by funext u; omega
    rw [hsimp] at this; omega
  rw [hsub]
  congr 1; funext u
  simp only [oneBitAdvantage, stepDist]
  congr 1
  congr 1
  apply finSum_congr; intro s
  rw [splice_step_eq hk G u s]

/-- **Blum–Micali PRG Length Extension Theorem (1984)**:
    If every 1-bit distinguisher `A : Fin N → Bool → Bool` has cleared-integer
    advantage `|oneBitAdvantage G A| ≤ ε` (i.e., `-ε ≤ oneBitAdvantage G A ≤ ε`),
    then for every `m`-bit distinguisher `D : (Fin m → Bool) → Bool`,
    `|H_0 - H_m| ≤ m * 2^(m - 1) * ε` (equivalently, normalized advantage `≤ m · (ε / (2N))`). -/
theorem blum_micali_prg_extension {N m : Nat} (G : Fin N → Fin N × Bool)
    (D : (Fin m → Bool) → Bool) (ε : Int)
    (hPRG : ∀ A : Fin N → Bool → Bool, -ε ≤ oneBitAdvantage G A ∧ oneBitAdvantage G A ≤ ε) :
    -(m : Int) * ((2 ^ m : Nat) * ε) ≤
      2 * (hybridSum G D 0 (Nat.zero_le m) - hybridSum G D m (Nat.le_refl m)) ∧
    2 * (hybridSum G D 0 (Nat.zero_le m) - hybridSum G D m (Nat.le_refl m)) ≤
      (m : Int) * ((2 ^ m : Nat) * ε) := by
  -- Helper: bound `|cubeSum f| ≤ 2^k * ε` when `|f u| ≤ ε`
  have hcube_bound : ∀ {k : Nat} (f : (Fin k → Bool) → Int),
      (∀ u, -ε ≤ f u ∧ f u ≤ ε) →
      -((2 ^ k : Nat) : Int) * ε ≤ cubeSum f ∧ cubeSum f ≤ ((2 ^ k : Nat) : Int) * ε := by
    intro k
    induction k with
    | zero =>
      intro f hf; simp only [cubeSum, Nat.pow_zero]
      have h1 : ((1 : Nat) : Int) = 1 := rfl
      rw [h1, Int.neg_mul, Int.one_mul]
      exact hf _
    | succ k ih =>
      intro f hf
      simp only [cubeSum, Nat.pow_succ, Int.natCast_mul]
      have h1 := ih (fun r => f (fun i => match i with | ⟨0, _⟩ => false | ⟨j + 1, hj⟩ => r ⟨j, Nat.lt_of_succ_lt_succ hj⟩)) (fun _ => hf _)
      have h2 := ih (fun r => f (fun i => match i with | ⟨0, _⟩ => true | ⟨j + 1, hj⟩ => r ⟨j, Nat.lt_of_succ_lt_succ hj⟩)) (fun _ => hf _)
      have h2i : ((2 : Nat) : Int) = 2 := rfl
      rw [h2i]
      have hmul : ((2 ^ k : Nat) : Int) * 2 * ε = ((2 ^ k : Nat) : Int) * ε + ((2 ^ k : Nat) : Int) * ε := by
        rw [Int.mul_assoc, Int.mul_comm 2 ε, ← Int.mul_assoc]; omega
      have hneg : -(((2 ^ k : Nat) : Int) * 2) * ε = -(((2 ^ k : Nat) : Int) * ε) + -(((2 ^ k : Nat) : Int) * ε) := by
        rw [Int.neg_mul, hmul]; omega
      have hneg1 : -((2 ^ k : Nat) : Int) * ε = -(((2 ^ k : Nat) : Int) * ε) := Int.neg_mul _ _
      rw [hneg1] at h1 h2
      rw [hneg, hmul]
      omega
  -- Telescoping induction on `j ≤ m`: `|2 * (H_0 - H_j)| ≤ j * (2^m * ε)`
  have htele : ∀ (j : Nat) (hj : j ≤ m),
      -(j : Int) * ((2 ^ m : Nat) * ε) ≤
        2 * (hybridSum G D 0 (Nat.zero_le m) - hybridSum G D j hj) ∧
      2 * (hybridSum G D 0 (Nat.zero_le m) - hybridSum G D j hj) ≤
        (j : Int) * ((2 ^ m : Nat) * ε) := by
    intro j
    induction j with
    | zero =>
      intro hj; simp
    | succ j ih =>
      intro hj
      have hj0 : j ≤ m := Nat.le_of_succ_le hj
      have hprev := ih hj0
      have hstep := hybrid_step_eq_onebit_dist hj G D
      have hcb := hcube_bound (fun u : Fin j → Bool => oneBitAdvantage G (stepDist hj G D u))
                              (fun u => hPRG _)
      have hpow_split : 2 * (((2 ^ (m - (j + 1)) : Nat) : Int) * ((2 ^ j : Nat) : Int)) =
          ((2 ^ m : Nat) : Int) := by
        have hnat : 2 * (2 ^ (m - (j + 1)) * 2 ^ j) = 2 ^ m := by
          rw [← Nat.pow_add, ← Nat.pow_succ']
          congr 1; omega
        have hcast : ((2 * (2 ^ (m - (j + 1)) * 2 ^ j) : Nat) : Int) = ((2 ^ m : Nat) : Int) := by
          rw [hnat]
        simpa [Int.natCast_mul] using hcast
      have hnonneg : (0 : Int) ≤ 2 * ((2 ^ (m - (j + 1)) : Nat) : Int) := by
        have : (0 : Int) ≤ (2 ^ (m - (j + 1)) : Nat) := Int.natCast_nonneg _
        omega
      have hlo := Int.mul_le_mul_of_nonneg_left hcb.1 hnonneg
      have hhi := Int.mul_le_mul_of_nonneg_left hcb.2 hnonneg
      have hlo_rw : 2 * ((2 ^ (m - (j + 1)) : Nat) : Int) * (-((2 ^ j : Nat) : Int) * ε) =
          -(((2 ^ m : Nat) : Int) * ε) := by
        rw [Int.neg_mul, Int.mul_neg, ← Int.mul_assoc, Int.mul_assoc 2, hpow_split]
      have hhi_rw : 2 * ((2 ^ (m - (j + 1)) : Nat) : Int) * (((2 ^ j : Nat) : Int) * ε) =
          ((2 ^ m : Nat) : Int) * ε := by
        rw [← Int.mul_assoc, Int.mul_assoc 2, hpow_split]
      rw [hlo_rw] at hlo
      rw [hhi_rw] at hhi
      have h2step : 2 * (hybridSum G D j hj0 - hybridSum G D (j + 1) hj) =
          2 * ((2 ^ (m - (j + 1)) : Nat) : Int) *
            cubeSum (fun u : Fin j → Bool => oneBitAdvantage G (stepDist hj G D u)) := by
        rw [hstep, Int.mul_assoc]
      have hsucc1 : ((j + 1 : Nat) : Int) * (((2 ^ m : Nat) : Int) * ε) =
          (j : Int) * (((2 ^ m : Nat) : Int) * ε) + ((2 ^ m : Nat) : Int) * ε := by
        rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
      have hsucc2 : -((j + 1 : Nat) : Int) * (((2 ^ m : Nat) : Int) * ε) =
          -(j : Int) * (((2 ^ m : Nat) : Int) * ε) + -(((2 ^ m : Nat) : Int) * ε) := by
        rw [Int.neg_mul, hsucc1, Int.neg_mul]; omega
      rw [hsucc1, hsucc2]
      omega
  exact htele m (Nat.le_refl m)

#print axioms hybrid_zero_eq_prg
#print axioms hybrid_m_eq_uniform
#print axioms hybrid_step_eq_onebit_dist
#print axioms blum_micali_prg_extension

end ComplexityTheory.BlumMicaliPRG
