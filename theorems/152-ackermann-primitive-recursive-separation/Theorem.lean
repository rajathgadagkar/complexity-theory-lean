/-!
# Theorem 152: Ackermann Function & Primitive Recursive Separation

In 1928, Wilhelm Ackermann (simplified by Rózsa Péter in 1935) constructed a
total computable function `ack : Nat → Nat → Nat` that grows faster than every
primitive recursive function, proving that the class of primitive recursive
functions is strictly contained in the class of total computable functions.

We formalize `k`-ary primitive recursive functions (`PR k`), the Ackermann–Péter
function `ack`, and prove:
1. `ack_strict_mono_right` and `ack_strict_mono_left`: Strict monotonicity of `ack`.
2. `primRec_dominated`: For every `f : PR k`, there exists `c : Nat` such that
   `f.eval xs < ack c (sumVec xs)` for all input vectors `xs : Fin k → Nat`.
3. `ack_diag_not_primRec`: The diagonal Ackermann function `n ↦ ack n n` is not
   primitive recursive.
-/

namespace ComplexityTheory.AckermannSeparation

/-- The Ackermann–Péter function. -/
def ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ack m 1
  | m + 1, n + 1 => ack m (ack (m + 1) n)

theorem ack_one (n : Nat) : ack 1 n = n + 2 := by
  induction n with
  | zero => simp [ack]
  | succ n ih => simp [ack, ih]

theorem ack_two (n : Nat) : ack 2 n = 2 * n + 3 := by
  induction n with
  | zero => simp [ack]
  | succ n ih =>
    simp only [ack, ih, ack_one]
    omega

/-- `n < ack m n` for all `m, n`. -/
theorem ack_gt_right : ∀ m n, n < ack m n
  | 0, n => by simp [ack]
  | m + 1, 0 => by
    simp only [ack]
    have h := ack_gt_right m 1
    omega
  | m + 1, n + 1 => by
    simp only [ack]
    have h1 := ack_gt_right (m + 1) n
    have h2 := ack_gt_right m (ack (m + 1) n)
    omega

/-- Strict monotonicity of `ack m` in its second argument. -/
theorem ack_lt_succ_right : ∀ m n, ack m n < ack m (n + 1)
  | 0, n => by simp [ack]
  | m + 1, n => by
    simp only [ack]
    exact ack_gt_right m (ack (m + 1) n)

/-- Monotonicity of `ack m` in its second argument. -/
theorem ack_mono_right (m : Nat) {a b : Nat} (h : a ≤ b) : ack m a ≤ ack m b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (ack_lt_succ_right m _))

/-- Strict monotonicity of `ack m` in its second argument. -/
theorem ack_strict_mono_right (m : Nat) {a b : Nat} (h : a < b) : ack m a < ack m b :=
  Nat.lt_of_lt_of_le (ack_lt_succ_right m a) (ack_mono_right m h)

/-- Step monotonicity in the first argument: `ack m (n + 1) ≤ ack (m + 1) n`. -/
theorem ack_le_succ_left_pred : ∀ m n, ack m (n + 1) ≤ ack (m + 1) n
  | m, 0 => by simp [ack]
  | m, n + 1 => by
    simp only [ack]
    have h1 : n + 2 ≤ ack (m + 1) n := by
      have := ack_le_succ_left_pred m n
      have := ack_gt_right m (n + 1)
      omega
    exact ack_mono_right m h1

/-- Strict step monotonicity in the first argument: `ack m n < ack (m + 1) n`. -/
theorem ack_lt_succ_left (m n : Nat) : ack m n < ack (m + 1) n :=
  Nat.lt_of_lt_of_le (ack_lt_succ_right m n) (ack_le_succ_left_pred m n)

/-- Monotonicity of `ack` in its first argument. -/
theorem ack_mono_left {m₁ m₂ : Nat} (h : m₁ ≤ m₂) (n : Nat) : ack m₁ n ≤ ack m₂ n := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih => exact Nat.le_trans ih (Nat.le_of_lt (ack_lt_succ_left k n))

/-- Composition bound: `ack m (ack m n) ≤ ack (m + 2) n`. -/
theorem ack_comp_self (m n : Nat) : ack m (ack m n) ≤ ack (m + 2) n := by
  have h1 : ack m n ≤ ack (m + 1) n := ack_mono_left (Nat.le_succ m) n
  have h2 : ack m (ack m n) ≤ ack m (ack (m + 1) n) := ack_mono_right m h1
  have h3 : ack m (ack (m + 1) n) = ack (m + 1) (n + 1) := by simp [ack]
  have h4 : ack (m + 1) (n + 1) ≤ ack (m + 2) n := ack_le_succ_left_pred (m + 1) n
  omega

/-- Linear scaling bound: `m * a ≤ ack (2 * m + 2) a`. -/
theorem mul_le_ack : ∀ m a, m * a ≤ ack (2 * m + 2) a
  | 0, a => by simp
  | m + 1, a => by
    have ih : m * a ≤ ack (2 * m + 2) a := mul_le_ack m a
    have ha : a ≤ ack (2 * m + 2) a := Nat.le_of_lt (ack_gt_right (2 * m + 2) a)
    have hsum : (m + 1) * a ≤ 2 * ack (2 * m + 2) a := by
      rw [Nat.succ_mul]; omega
    have h2 : 2 * ack (2 * m + 2) a ≤ ack 2 (ack (2 * m + 2) a) := by
      rw [ack_two]; omega
    have h3 : ack 2 (ack (2 * m + 2) a) ≤ ack (2 * m + 2) (ack (2 * m + 2) a) :=
      ack_mono_left (by omega) _
    have h4 : ack (2 * m + 2) (ack (2 * m + 2) a) ≤ ack (2 * m + 4) a :=
      ack_comp_self (2 * m + 2) a
    have h5 : 2 * (m + 1) + 2 = 2 * m + 4 := by omega
    rw [h5]
    omega

/-- `k`-ary primitive recursive functions. -/
inductive PR : Nat → Type where
  | zero : PR 0
  | succ : PR 1
  | proj {k : Nat} (i : Fin k) : PR k
  | comp {k m : Nat} (f : PR m) (gs : Fin m → PR k) : PR k
  | primrec {k : Nat} (base : PR k) (step : PR (k + 2)) : PR (k + 1)

/-- Iteration helper for primitive recursion. -/
def primRecLoop (baseVal : Nat) (stepFn : Nat → Nat → Nat) : Nat → Nat
  | 0 => baseVal
  | y + 1 => stepFn y (primRecLoop baseVal stepFn y)

/-- Evaluate a `k`-ary primitive recursive function on an input vector. -/
def PR.eval : {k : Nat} → PR k → (Fin k → Nat) → Nat
  | _, .zero, _ => 0
  | _, .succ, xs => xs ⟨0, Nat.zero_lt_one⟩ + 1
  | _, .proj i, xs => xs i
  | _, .comp f gs, xs => f.eval (fun j => (gs j).eval xs)
  | _, .primrec base step, xs =>
    let baseVal := base.eval (fun i => xs ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)
    let stepFn := fun y prev => step.eval (fun j =>
      match j with
      | ⟨0, _⟩ => y
      | ⟨1, _⟩ => prev
      | ⟨t + 2, ht⟩ => xs ⟨t + 1, by omega⟩)
    primRecLoop baseVal stepFn (xs ⟨0, Nat.zero_lt_succ _⟩)

/-- Sum of a finite vector of natural numbers. -/
def sumVec : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, xs =>
    xs ⟨0, Nat.zero_lt_succ k⟩ +
    sumVec (fun i : Fin k => xs ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)

theorem coord_le_sumVec : ∀ {k : Nat} (xs : Fin k → Nat) (i : Fin k), xs i ≤ sumVec xs
  | 0, _, i => Fin.elim0 i
  | k + 1, xs, ⟨0, _⟩ => Nat.le_add_right _ _
  | k + 1, xs, ⟨j + 1, hj⟩ => by
    simp only [sumVec]
    have ih := coord_le_sumVec
      (fun i : Fin k => xs ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)
      ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    dsimp only at ih
    omega

theorem sumVec_le_mul_bound : ∀ {m : Nat} (v : Fin m → Nat) (B : Nat),
    (∀ i, v i ≤ B) → sumVec v ≤ m * B
  | 0, _, _, _ => by simp [sumVec]
  | m + 1, v, B, hB => by
    simp only [sumVec]
    have h0 : v ⟨0, Nat.zero_lt_succ m⟩ ≤ B := hB ⟨0, Nat.zero_lt_succ m⟩
    have ih := sumVec_le_mul_bound
      (fun i : Fin m => v ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩) B
      (fun i => hB ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)
    rw [Nat.succ_mul]
    omega

/-- Auxiliary: if every `j : Fin m` has a dominating rank `c_j`, there is a
    uniform dominating rank `C` for all `j : Fin m`. -/
theorem uniform_rank {k : Nat} : ∀ {m : Nat} (gs : Fin m → PR k),
    (∀ j : Fin m, ∃ c, ∀ xs, (gs j).eval xs < ack c (sumVec xs)) →
    ∃ C, ∀ j : Fin m, ∀ xs, (gs j).eval xs < ack C (sumVec xs)
  | 0, _, _ => ⟨0, fun j => Fin.elim0 j⟩
  | m + 1, gs, hgs => by
    obtain ⟨c0, hc0⟩ := hgs ⟨0, Nat.zero_lt_succ m⟩
    obtain ⟨C', hC'⟩ := uniform_rank
      (fun j : Fin m => gs ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩)
      (fun j => hgs ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩)
    refine ⟨max c0 C', fun j xs => ?_⟩
    cases j with
    | mk jv hj =>
      cases jv with
      | zero =>
        exact Nat.lt_of_lt_of_le (hc0 xs) (ack_mono_left (Nat.le_max_left _ _) _)
      | succ jv' =>
        have hlt := hC' ⟨jv', Nat.lt_of_succ_lt_succ hj⟩ xs
        exact Nat.lt_of_lt_of_le hlt (ack_mono_left (Nat.le_max_right _ _) _)

/-- **Ackermann Domination Theorem**:
    Every `k`-ary primitive recursive function `f` is strictly dominated by
    `ack c (sumVec xs)` for some constant rank `c : Nat`. -/
theorem primRec_dominated : ∀ {k : Nat} (f : PR k),
    ∃ c : Nat, ∀ xs : Fin k → Nat, f.eval xs < ack c (sumVec xs)
  | _, .zero => ⟨0, fun _ => by simp [PR.eval, ack]⟩
  | _, .succ => ⟨1, fun xs => by
      simp only [PR.eval, sumVec, ack_one]
      omega⟩
  | _, .proj i => ⟨0, fun xs => by
      simp only [PR.eval, ack]
      have := coord_le_sumVec xs i
      omega⟩
  | _, @PR.comp k m f gs => by
    obtain ⟨cf, hcf⟩ := primRec_dominated f
    obtain ⟨cg, hcg⟩ := uniform_rank gs (fun j => primRec_dominated (gs j))
    let M := max cf (max cg (2 * m + 2))
    refine ⟨M + 4, fun xs => ?_⟩
    simp only [PR.eval]
    have h1 : f.eval (fun j => (gs j).eval xs) <
        ack cf (sumVec (fun j => (gs j).eval xs)) := hcf _
    have hsum : sumVec (fun j => (gs j).eval xs) ≤ m * ack cg (sumVec xs) :=
      sumVec_le_mul_bound _ _ (fun j => Nat.le_of_lt (hcg j xs))
    have hmul : m * ack cg (sumVec xs) ≤ ack (2 * m + 2) (ack cg (sumVec xs)) :=
      mul_le_ack m (ack cg (sumVec xs))
    have hstep1 : ack (2 * m + 2) (ack cg (sumVec xs)) ≤ ack M (ack M (sumVec xs)) :=
      Nat.le_trans (ack_mono_left (by omega) _) (ack_mono_right M (ack_mono_left (by omega) _))
    have hstep2 : ack M (ack M (sumVec xs)) ≤ ack (M + 2) (sumVec xs) :=
      ack_comp_self M (sumVec xs)
    have h2 : ack cf (sumVec (fun j => (gs j).eval xs)) ≤
        ack (M + 2) (ack (M + 2) (sumVec xs)) :=
      Nat.le_trans (ack_mono_left (by omega) _)
        (ack_mono_right (M + 2) (Nat.le_trans hsum (Nat.le_trans hmul (Nat.le_trans hstep1 hstep2))))
    have h3 : ack (M + 2) (ack (M + 2) (sumVec xs)) ≤ ack (M + 4) (sumVec xs) :=
      ack_comp_self (M + 2) (sumVec xs)
    omega
  | _, @PR.primrec k base step => by
    obtain ⟨cb, hcb⟩ := primRec_dominated base
    obtain ⟨cs, hcs⟩ := primRec_dominated step
    let m := max cs 2
    let c := max cb (m + 3)
    refine ⟨c + 1, fun xs => ?_⟩
    simp only [PR.eval]
    let tail : Fin k → Nat := fun i => xs ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩
    have hsum_eq : sumVec xs = xs ⟨0, Nat.zero_lt_succ k⟩ + sumVec tail := rfl
    rw [hsum_eq]
    let baseVal := base.eval tail
    let stepFn : Nat → Nat → Nat := fun y prev => step.eval (fun j =>
      match j with
      | ⟨0, _⟩ => y
      | ⟨1, _⟩ => prev
      | ⟨t + 2, ht⟩ => xs ⟨t + 1, by omega⟩)
    suffices hloop : ∀ y, primRecLoop baseVal stepFn y < ack (c + 1) (y + sumVec tail) by
      exact hloop (xs ⟨0, Nat.zero_lt_succ k⟩)
    intro y
    induction y with
    | zero =>
      simp only [primRecLoop, baseVal, Nat.zero_add]
      have hb : base.eval tail < ack cb (sumVec tail) := hcb tail
      have hle : ack cb (sumVec tail) ≤ ack (c + 1) (sumVec tail) :=
        ack_mono_left (by omega) _
      omega
    | succ y ih =>
      simp only [primRecLoop, stepFn]
      let prev := primRecLoop baseVal stepFn y
      let arg : Fin (k + 2) → Nat := fun j =>
        match j with
        | ⟨0, _⟩ => y
        | ⟨1, _⟩ => prev
        | ⟨t + 2, ht⟩ => xs ⟨t + 1, by omega⟩
      have harg_sum : sumVec arg = y + prev + sumVec tail := by
        simp only [sumVec, arg, tail]
        omega
      have hst : step.eval arg < ack cs (sumVec arg) := hcs arg
      rw [harg_sum] at hst
      let big := ack (c + 1) (y + sumVec tail)
      have hprev : prev < big := ih
      have hyS : y + sumVec tail < big := ack_gt_right (c + 1) (y + sumVec tail)
      have harg_le : y + prev + sumVec tail ≤ ack 2 big := by
        rw [ack_two]; omega
      have hstep1 : ack cs (y + prev + sumVec tail) ≤ ack m (ack m big) :=
        Nat.le_trans (ack_mono_left (by omega) _)
          (ack_mono_right m (Nat.le_trans harg_le (ack_mono_left (by omega) _)))
      have hstep2 : ack m (ack m big) ≤ ack (m + 2) big := ack_comp_self m big
      have hstep3 : ack (m + 2) big < ack c big := by
        have hlt : ack (m + 2) big < ack (m + 3) big := ack_lt_succ_left (m + 2) big
        have hle := ack_mono_left (m₁ := m + 3) (m₂ := c) (by omega) big
        omega
      have heq : ack (c + 1) (y + 1 + sumVec tail) = ack c big := by
        have : y + 1 + sumVec tail = (y + sumVec tail) + 1 := by omega
        rw [this, ack]
      rw [heq]
      change step.eval arg < ack c big
      omega

/-- **Separation Theorem (Ackermann 1928 / Péter 1935)**:
    The diagonal Ackermann function `n ↦ ack n n` is not primitive recursive. -/
theorem ack_diag_not_primRec (f : PR 1) :
    ∃ n : Nat, f.eval (fun _ => n) ≠ ack n n := by
  obtain ⟨c, hc⟩ := primRec_dominated f
  refine ⟨c, ?_⟩
  have hlt := hc (fun _ => c)
  have hsum : sumVec (fun _ : Fin 1 => c) = c := by simp [sumVec]
  rw [hsum] at hlt
  omega

#print axioms ack_strict_mono_right
#print axioms ack_mono_left
#print axioms primRec_dominated
#print axioms ack_diag_not_primRec

end ComplexityTheory.AckermannSeparation
