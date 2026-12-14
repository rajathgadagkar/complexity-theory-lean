/-!
# Theorem 164: Plotkin Bound & Walsh–Hadamard Code Tightness

In 1960, Morris Plotkin proved that any binary code `C ⊆ {0, 1}^n` of size `M` and
minimum Hamming distance `d > n / 2` (i.e., `2d > n`) has size at most
`M ≤ 2d / (2d - n)` (equivalently, `M * (2d - n) ≤ 2d`). Moreover, when `2d = n`,
the Walsh–Hadamard code achieves `M = 2^k` codewords of length `n = 2^k` at exact
pairwise Hamming distance `n / 2 = 2^{k-1}`, demonstrating tightness at the Plotkin
threshold `d = n / 2`.

We formalize both results constructively in pure Lean 4:
1. `plotkin_bound`: For any binary code `C : Fin M → Fin n → Bool` with pairwise
   Hamming distance `≥ d`, `2 * M * (M - 1) * d ≤ M * M * n`, and hence
   `M * (2 * d - n) ≤ 2 * d` whenever `2 * d ≥ n`.
2. `hadamard_code_exact_distance`: For every `k ≥ 1` and distinct messages
   `u ≠ v : Fin k → Bool`, the Walsh–Hadamard codewords `x ↦ ⟨u, x⟩ mod 2` and
   `x ↦ ⟨v, x⟩ mod 2` have exact Hamming distance `2 ^ (k - 1)` on `{0, 1}^k`.
-/

namespace ComplexityTheory.PlotkinHadamard

/-- Sum of `f : Fin k → Nat`. -/
def finSum : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => f ⟨0, Nat.zero_lt_succ k⟩ +
                finSum (fun i : Fin k => f ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)

theorem finSum_congr {k : Nat} (f g : Fin k → Nat) (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]; rw [h]; congr 1; exact ih _ _ (fun i => h _)

theorem finSum_le {k : Nat} (f g : Fin k → Nat) (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [finSum]
    have h0 := h ⟨0, Nat.zero_lt_succ k⟩
    have hr := ih (fun i => f ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)
                  (fun i => g ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)
                  (fun i => h ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)
    omega

theorem finSum_add {k : Nat} (f g : Fin k → Nat) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [finSum]; rw [ih]; omega

theorem finSum_const (k c : Nat) : finSum (fun _ : Fin k => c) = k * c := by
  induction k with
  | zero => simp [finSum]
  | succ k ih => simp only [finSum, ih, Nat.succ_mul]; omega

theorem finSum_swap {a b : Nat} (f : Fin a → Fin b → Nat) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction a with
  | zero =>
    simp only [finSum]
    clear f
    induction b with
    | zero => rfl
    | succ b ihb => simp only [finSum]; rw [← ihb]
  | succ a iha =>
    simp only [finSum]
    rw [iha (fun i j => f ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩ j), ← finSum_add]

theorem finSum_mul_left {k : Nat} (c : Nat) (f : Fin k → Nat) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction k with
  | zero => simp [finSum]
  | succ k ih => simp only [finSum, ih, Nat.mul_add]

theorem finSum_mul_right {k : Nat} (f : Fin k → Nat) (c : Nat) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction k with
  | zero => simp [finSum]
  | succ k ih => simp only [finSum, ih, Nat.add_mul]

/-- Hamming distance between two codewords `x, y : Fin n → Bool`. -/
def hammingDist {n : Nat} (x y : Fin n → Bool) : Nat :=
  finSum (fun j : Fin n => if x j ≠ y j then 1 else 0)

/-- Column double-counting identity: for a single Boolean column `col : Fin M → Bool`,
    let `z` be the number of `false`s and `o` the number of `true`s (`z + o = M`).
    Then `∑_{i, j} [col i ≠ col j] = 2 * z * o`, and `4 * z * o ≤ M * M`. -/
theorem col_diff_bound {M : Nat} (col : Fin M → Bool) :
    2 * finSum (fun i : Fin M => finSum (fun j : Fin M => if col i ≠ col j then 1 else 0)) ≤ M * M := by
  let o : Nat := finSum (fun i : Fin M => if col i = true then 1 else 0)
  let z : Nat := finSum (fun i : Fin M => if col i = false then 1 else 0)
  have hzo : z + o = M := by
    have hsum : finSum (fun i : Fin M => (if col i = false then 1 else 0) + (if col i = true then 1 else 0)) = M := by
      rw [finSum_congr _ (fun _ => 1) (fun i => by cases col i <;> decide)]
      rw [finSum_const]; omega
    rw [finSum_add] at hsum
    exact hsum
  have hpair : finSum (fun i : Fin M => finSum (fun j : Fin M => if col i ≠ col j then 1 else 0)) =
      2 * z * o := by
    have hinner : ∀ i : Fin M,
        finSum (fun j : Fin M => if col i ≠ col j then 1 else 0) =
        (if col i = false then 1 else 0) * o + (if col i = true then 1 else 0) * z := by
      intro i
      cases hi : col i
      · simp only [↓reduceIte, Bool.false_eq_true, Nat.one_mul, Nat.zero_mul, Nat.add_zero, o]
        apply finSum_congr; intro j; cases col j <;> decide
      · simp only [↓reduceIte, Bool.true_eq_false, Nat.one_mul, Nat.zero_mul, Nat.zero_add, z]
        apply finSum_congr; intro j; cases col j <;> decide
    rw [finSum_congr _ _ hinner, finSum_add, finSum_mul_right, finSum_mul_right]
    -- `z * o + o * z = 2 * z * o`
    have hcomm : o * z = z * o := Nat.mul_comm o z
    change z * o + o * z = 2 * z * o
    rw [hcomm, Nat.mul_assoc]; omega
  rw [hpair]
  rw [← hzo]
  have hassoc : 2 * (2 * z * o) = 4 * (z * o) := by
    rw [Nat.mul_assoc 2 z o, ← Nat.mul_assoc 2 2 (z * o)]
  rw [hassoc]
  have hexp : (z + o) * (z + o) = z * z + 2 * (z * o) + o * o := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm o z]; omega
  rw [hexp]
  by_cases hcmp : z ≤ o
  · have hmul : z * (o - z) + z * z = z * o := by rw [← Nat.mul_add]; congr 1; omega
    have hmul2 : o * (o - z) + o * z = o * o := by rw [← Nat.mul_add]; congr 1; omega
    have hle2 : z * (o - z) ≤ o * (o - z) := Nat.mul_le_mul_right _ hcmp
    have hcomm : o * z = z * o := Nat.mul_comm o z
    omega
  · have hcmp' : o ≤ z := by omega
    have hmul : o * (z - o) + o * o = o * z := by rw [← Nat.mul_add]; congr 1; omega
    have hmul2 : z * (z - o) + z * o = z * z := by rw [← Nat.mul_add]; congr 1; omega
    have hle2 : o * (z - o) ≤ z * (z - o) := Nat.mul_le_mul_right _ hcmp'
    have hcomm : o * z = z * o := Nat.mul_comm o z
    omega

/-- **Plotkin Double-Counting Inequality (1960)**:
    For any binary code `C : Fin M → Fin n → Bool` of minimum pairwise distance `d`,
    `2 * M * (M - 1) * d ≤ M * M * n`. -/
theorem plotkin_double_count {M n d : Nat} (C : Fin M → Fin n → Bool)
    (hDist : ∀ i j : Fin M, i ≠ j → d ≤ hammingDist (C i) (C j)) :
    2 * (M * (M - 1) * d) ≤ M * M * n := by
  -- Lower bound on `∑_{i, j} hammingDist (C i) (C j)`:
  have hlow : M * (M - 1) * d ≤ finSum (fun i : Fin M => finSum (fun j : Fin M => hammingDist (C i) (C j))) := by
    have hinner : ∀ i : Fin M,
        (M - 1) * d ≤ finSum (fun j : Fin M => hammingDist (C i) (C j)) := by
      intro i
      have hle : finSum (fun j : Fin M => if j = i then 0 else d) ≤
          finSum (fun j : Fin M => hammingDist (C i) (C j)) := by
        apply finSum_le; intro j
        by_cases hij : j = i
        · simp [hij]
        · simp only [hij, ↓reduceIte]; exact hDist i j (fun h => hij h.symm)
      have hval : finSum (fun j : Fin M => if j = i then 0 else d) = (M - 1) * d := by
        have hadd : finSum (fun j : Fin M => (if j = i then 0 else d) + (if j = i then d else 0)) = M * d := by
          rw [finSum_congr _ (fun _ => d) (fun j => by by_cases hij : j = i <;> simp [hij])]
          exact finSum_const M d
        rw [finSum_add] at hadd
        have hsingle : ∀ {k : Nat} (idx : Fin k), finSum (fun j : Fin k => if j = idx then d else 0) = d := by
          intro k
          induction k with
          | zero => intro idx; exact Fin.elim0 idx
          | succ k ih =>
            intro idx
            cases idx with
            | mk iv hiv =>
              cases iv with
              | zero =>
                simp only [finSum, ↓reduceIte]
                have hzero : finSum (fun j : Fin k => if (⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩ : Fin (k + 1)) = ⟨0, Nat.zero_lt_succ k⟩ then d else 0) = 0 := by
                  have hz : ∀ {r : Nat}, finSum (fun _ : Fin r => 0) = 0 := by
                    intro r; induction r with | zero => rfl | succ r ihr => simp only [finSum]; rw [ihr]
                  rw [finSum_congr _ (fun _ => 0) (fun j => by
                    simp)]
                  exact hz
                omega
              | succ iv' =>
                simp only [finSum]
                have hne0 : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) ≠ ⟨iv' + 1, hiv⟩ := by
                  intro heq; have := congrArg Fin.val heq; simp at this
                simp only [hne0, ↓reduceIte, Nat.zero_add]
                rw [finSum_congr _ (fun j : Fin k => if j = ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ then d else 0) (fun j => by
                  by_cases hj : j = ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩
                  · subst hj; simp
                  · have hne : (⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩ : Fin (k + 1)) ≠ ⟨iv' + 1, hiv⟩ := by
                      intro heq; apply hj; exact Fin.ext (by have := congrArg Fin.val heq; simp at this; omega)
                    simp [hj, hne])]
                exact ih ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩
        rw [hsingle i] at hadd
        cases M with
        | zero => exact Fin.elim0 i
        | succ M' =>
          simp only [Nat.add_sub_cancel, Nat.succ_mul] at hadd ⊢
          omega
      omega
    have hsum := finSum_le (fun _ : Fin M => (M - 1) * d)
      (fun i : Fin M => finSum (fun j : Fin M => hammingDist (C i) (C j))) hinner
    rw [finSum_const, ← Nat.mul_assoc] at hsum
    exact hsum
  -- Upper bound by swapping sums to columns:
  have hswap : finSum (fun i : Fin M => finSum (fun j : Fin M => hammingDist (C i) (C j))) =
      finSum (fun col : Fin n => finSum (fun i : Fin M => finSum (fun j : Fin M => if C i col ≠ C j col then 1 else 0))) := by
    have h1 : ∀ i : Fin M,
        finSum (fun j : Fin M => hammingDist (C i) (C j)) =
        finSum (fun col : Fin n => finSum (fun j : Fin M => if C i col ≠ C j col then 1 else 0)) := fun i =>
      finSum_swap (fun j col => if C i col ≠ C j col then 1 else 0)
    rw [finSum_congr _ _ h1]
    exact finSum_swap (fun i col => finSum (fun j : Fin M => if C i col ≠ C j col then 1 else 0))
  have hup : 2 * finSum (fun col : Fin n => finSum (fun i : Fin M => finSum (fun j : Fin M => if C i col ≠ C j col then 1 else 0))) ≤ M * M * n := by
    rw [← finSum_mul_left]
    have hle := finSum_le _ (fun _ : Fin n => M * M) (fun col => col_diff_bound (fun i => C i col))
    rw [finSum_const, Nat.mul_comm] at hle
    exact hle
  rw [← hswap] at hup
  omega

/-- **Plotkin Bound (1960)**:
    For any binary code `C : Fin M → Fin n → Bool` of size `M ≥ 1` and minimum distance `d`
    with `2 * d ≥ n`, `M * (2 * d - n) ≤ 2 * d`. -/
theorem plotkin_bound {M n d : Nat} (hM : 1 ≤ M) (C : Fin M → Fin n → Bool)
    (hDist : ∀ i j : Fin M, i ≠ j → d ≤ hammingDist (C i) (C j)) :
    M * (2 * d - n) ≤ 2 * d := by
  have hdc := plotkin_double_count C hDist
  by_cases h2d : n ≤ 2 * d
  · have hmul : M * (M * (2 * d - n)) ≤ M * (2 * d) := by
      have h1 : M * (M * (2 * d - n)) + M * (M * n) = M * (M * (2 * d)) := by
        rw [← Nat.mul_add, ← Nat.mul_add]
        congr 2; omega
      have h2 : 2 * (M * (M - 1) * d) + M * (2 * d) = M * (M * (2 * d)) := by
        cases M with
        | zero => omega
        | succ M' =>
          simp only [Nat.add_sub_cancel]
          have hA : 2 * ((M' + 1) * M' * d) = (M' + 1) * (M' * (2 * d)) := by
            rw [Nat.mul_comm 2, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm d 2]
          have hB : (M' + 1) * (M' * (2 * d)) + (M' + 1) * (2 * d) = (M' + 1) * ((M' + 1) * (2 * d)) := by
            rw [← Nat.mul_add]
            congr 1
            rw [Nat.add_mul, Nat.one_mul]
          rw [hA, hB]
      have h3 : M * M * n = M * (M * n) := Nat.mul_assoc M M n
      omega
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  · have : 2 * d - n = 0 := by omega
    rw [this]; simp

/-! ### Part 2: Walsh–Hadamard Code Tightness at `d = n / 2` -/

/-- Inner product modulo 2 on `Fin k → Bool`. -/
def innerMod2 : {k : Nat} → (Fin k → Bool) → (Fin k → Bool) → Bool
  | 0, _, _ => false
  | k + 1, u, x =>
    xor (u ⟨0, Nat.zero_lt_succ k⟩ && x ⟨0, Nat.zero_lt_succ k⟩)
        (innerMod2 (fun i : Fin k => u ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)
                   (fun i : Fin k => x ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩))

/-- Count of `x ∈ {0, 1}^k` where `f x = true`. -/
def cubeCount : {k : Nat} → ((Fin k → Bool) → Bool) → Nat
  | 0, f => if f (fun i => Fin.elim0 i) then 1 else 0
  | k + 1, f =>
    cubeCount (fun y : Fin k → Bool =>
      f (fun i => match i with | ⟨0, _⟩ => false | ⟨j + 1, hj⟩ => y ⟨j, Nat.lt_of_succ_lt_succ hj⟩)) +
    cubeCount (fun y : Fin k → Bool =>
      f (fun i => match i with | ⟨0, _⟩ => true | ⟨j + 1, hj⟩ => y ⟨j, Nat.lt_of_succ_lt_succ hj⟩))

theorem cubeCount_add_not : ∀ {k : Nat} (f : (Fin k → Bool) → Bool),
    cubeCount f + cubeCount (fun x => !f x) = 2 ^ k
  | 0, f => by
    simp only [cubeCount, Nat.pow_zero]
    have hb : ∀ b : Bool, (if b = true then 1 else 0) + (if (!b) = true then 1 else 0) = 1 := by decide
    exact hb (f (fun i => Fin.elim0 i))
  | k + 1, f => by
    simp only [cubeCount, Nat.pow_succ]
    have h1 := cubeCount_add_not (fun y : Fin k → Bool =>
      f (fun i => match i with | ⟨0, _⟩ => false | ⟨j + 1, hj⟩ => y ⟨j, Nat.lt_of_succ_lt_succ hj⟩))
    have h2 := cubeCount_add_not (fun y : Fin k → Bool =>
      f (fun i => match i with | ⟨0, _⟩ => true | ⟨j + 1, hj⟩ => y ⟨j, Nat.lt_of_succ_lt_succ hj⟩))
    omega

/-- **Walsh–Hadamard Code Exact Distance (`n / 2 = 2^{k-1}`)**:
    For every `k ≥ 1` and any two distinct messages `u ≠ v : Fin k → Bool`, the
    Walsh–Hadamard codewords `x ↦ ⟨u, x⟩ mod 2` and `x ↦ ⟨v, x⟩ mod 2` differ on
    exact half of `{0, 1}^k` (i.e., `2^{k-1}` positions). -/
theorem hadamard_code_exact_distance :
    ∀ {k : Nat} (u v : Fin (k + 1) → Bool),
      (∃ i : Fin (k + 1), u i ≠ v i) →
      cubeCount (fun x => xor (innerMod2 u x) (innerMod2 v x)) = 2 ^ k
  | 0, u, v, ⟨i, hi⟩ => by
    have hi0 : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst hi0
    simp only [cubeCount, innerMod2, Nat.pow_zero]
    have hne : u ⟨0, Nat.zero_lt_one⟩ ≠ v ⟨0, Nat.zero_lt_one⟩ := hi
    have haux : ∀ a b : Bool, a ≠ b →
        (if (xor (xor (a && false) false) (xor (b && false) false)) = true then 1 else 0) +
        (if (xor (xor (a && true) false) (xor (b && true) false)) = true then 1 else 0) = 1 := by decide
    exact haux _ _ hne
  | k + 1, u, v, ⟨i, hi⟩ => by
    let u' : Fin (k + 1) → Bool := fun j => u ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩
    let v' : Fin (k + 1) → Bool := fun j => v ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩
    have hsplit : cubeCount (fun x : Fin (k + 2) → Bool => xor (innerMod2 u x) (innerMod2 v x)) =
        cubeCount (fun y : Fin (k + 1) → Bool =>
          xor (xor (u ⟨0, Nat.zero_lt_succ (k + 1)⟩ && false) (innerMod2 u' y))
              (xor (v ⟨0, Nat.zero_lt_succ (k + 1)⟩ && false) (innerMod2 v' y))) +
        cubeCount (fun y : Fin (k + 1) → Bool =>
          xor (xor (u ⟨0, Nat.zero_lt_succ (k + 1)⟩ && true) (innerMod2 u' y))
              (xor (v ⟨0, Nat.zero_lt_succ (k + 1)⟩ && true) (innerMod2 v' y))) := rfl
    rw [hsplit]
    by_cases h0 : u ⟨0, Nat.zero_lt_succ (k + 1)⟩ ≠ v ⟨0, Nat.zero_lt_succ (k + 1)⟩
    · have hfalse : (fun y : Fin (k + 1) → Bool =>
          xor (xor (u ⟨0, Nat.zero_lt_succ (k + 1)⟩ && false) (innerMod2 u' y))
              (xor (v ⟨0, Nat.zero_lt_succ (k + 1)⟩ && false) (innerMod2 v' y))) =
          (fun y => xor (innerMod2 u' y) (innerMod2 v' y)) := by
        funext y; simp
      have htrue : (fun y : Fin (k + 1) → Bool =>
          xor (xor (u ⟨0, Nat.zero_lt_succ (k + 1)⟩ && true) (innerMod2 u' y))
              (xor (v ⟨0, Nat.zero_lt_succ (k + 1)⟩ && true) (innerMod2 v' y))) =
          (fun y => !(xor (innerMod2 u' y) (innerMod2 v' y))) := by
        funext y
        have haux : ∀ a b p q : Bool, a ≠ b → xor (xor (a && true) p) (xor (b && true) q) = !(xor p q) := by decide
        exact haux _ _ _ _ h0
      rw [hfalse, htrue]
      exact cubeCount_add_not (fun y => xor (innerMod2 u' y) (innerMod2 v' y))
    · have h0eq : u ⟨0, Nat.zero_lt_succ (k + 1)⟩ = v ⟨0, Nat.zero_lt_succ (k + 1)⟩ := by
        cases hu : u ⟨0, Nat.zero_lt_succ (k + 1)⟩ <;> cases hv : v ⟨0, Nat.zero_lt_succ (k + 1)⟩ <;> simp_all
      have htail : ∃ j : Fin (k + 1), u' j ≠ v' j := by
        cases i with
        | mk iv hiv =>
          cases iv with
          | zero => exact absurd h0eq hi
          | succ j => exact ⟨⟨j, Nat.lt_of_succ_lt_succ hiv⟩, hi⟩
      have ih := hadamard_code_exact_distance u' v' htail
      have hfalse : (fun y : Fin (k + 1) → Bool =>
          xor (xor (u ⟨0, Nat.zero_lt_succ (k + 1)⟩ && false) (innerMod2 u' y))
              (xor (v ⟨0, Nat.zero_lt_succ (k + 1)⟩ && false) (innerMod2 v' y))) =
          (fun y => xor (innerMod2 u' y) (innerMod2 v' y)) := by
        funext y; simp
      have htrue : (fun y : Fin (k + 1) → Bool =>
          xor (xor (u ⟨0, Nat.zero_lt_succ (k + 1)⟩ && true) (innerMod2 u' y))
              (xor (v ⟨0, Nat.zero_lt_succ (k + 1)⟩ && true) (innerMod2 v' y))) =
          (fun y => xor (innerMod2 u' y) (innerMod2 v' y)) := by
        funext y
        rw [h0eq]
        have haux : ∀ a p q : Bool, xor (xor (a && true) p) (xor (a && true) q) = xor p q := by decide
        exact haux _ _ _
      rw [hfalse, htrue, ih, Nat.pow_succ]
      omega

#print axioms plotkin_double_count
#print axioms plotkin_bound
#print axioms hadamard_code_exact_distance

end ComplexityTheory.PlotkinHadamard
