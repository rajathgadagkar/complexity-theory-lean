/-!
# Average-Case Complexity: Levin's Average-P, DistNP, and Domination

Authors of the original theorems:
  - Leonid A. Levin (1986), "Average Case Complete Problems"
  - Russell Impagliazzo (1995), "A Personal View of Average-Case Complexity"
  - Shai Ben-David, Benny Chor, Oded Goldreich, and Michael Luby (1992),
    "On the Theory of Average Case Complexity"

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
We formalize the foundational definitions and closure theorems of average-case
complexity from first principles over exact natural-number weighted distributions:

1. **Why Naive Expected Polynomial Time Fails (`naive_exp_not_closed_under_squaring`)**:
   We construct an explicit family of distributions on `2^n` inputs and a runtime
   $T(x)$ with $\mathbb{E}[T] < 2$ (constant expected time) whose square has
   $\mathbb{E}[T^2] > 2^n$ (exponential expected time), demonstrating why naive
   expected polynomial time is not machine-independent.

2. **Levin's Average Polynomial Time (`LevinAvgPoly`)**:
   A runtime $T$ is Levin average-polynomial with exponent $c \ge 1$ and bound $B$
   iff there exists $f : \alpha \to \mathbb{N}$ (representing $\lceil T(x)^{1/c} \rceil$)
   such that $\forall x,\; T(x) \le f(x)^c$ and $\mathbb{E}_{x \sim D}[f(x)] \le B$.
   We prove that `LevinAvgPoly` IS closed under:
   - arbitrary polynomial powers (`levin_closed_under_power`),
   - addition (`levin_closed_under_add`), and
   - multiplication (`levin_closed_under_mul`).

3. **Distributional Problems, Domination & Average-Case Reductions (`DistProblem`, `DominatedBy`, `AvgReduction`)**:
   We prove the **Domination Expectation Transfer Lemma** (`dominated_expectation_transfer`),
   **Closure of Levin AvgP under Average-Case Reductions** (`avgReduction_preserves_levinAvgPoly`),
   and **Transitivity of Domination and Average-Case Reductions** (`domination_trans`,
   `avgReduction_trans`).
-/

namespace ComplexityTheory.AverageCaseLevin

/-! ## Section 1: Finite Weighted Probability Distributions -/

/-- Sum of a `Nat`-valued function over a list. -/
def sumList {α : Type} (ls : List α) (f : α → Nat) : Nat :=
  ls.foldl (fun acc x => acc + f x) 0

private theorem foldl_add_shift {α : Type} (ls : List α) (f : α → Nat) (init : Nat) :
    ls.foldl (fun acc x => acc + f x) init = init + sumList ls f := by
  induction ls generalizing init with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp only [sumList, List.foldl_cons, Nat.zero_add] at ih ⊢
    rw [ih (init + f x), ih (f x)]
    omega

theorem sumList_nil {α : Type} (f : α → Nat) : sumList [] f = 0 := rfl

theorem sumList_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    sumList (x :: xs) f = f x + sumList xs f := by
  simp only [sumList, List.foldl_cons, Nat.zero_add]
  exact foldl_add_shift xs f (f x)

theorem sumList_le_sumList {α : Type} (ls : List α) (f g : α → Nat)
    (h : ∀ x ∈ ls, f x ≤ g x) :
    sumList ls f ≤ sumList ls g := by
  induction ls with
  | nil => simp [sumList_nil]
  | cons x xs ih =>
    rw [sumList_cons, sumList_cons]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem sumList_add {α : Type} (ls : List α) (f g : α → Nat) :
    sumList ls (fun x => f x + g x) = sumList ls f + sumList ls g := by
  induction ls with
  | nil => simp [sumList_nil]
  | cons x xs ih =>
    rw [sumList_cons, sumList_cons, sumList_cons, ih]
    omega

theorem sumList_mul_left {α : Type} (ls : List α) (c : Nat) (f : α → Nat) :
    sumList ls (fun x => c * f x) = c * sumList ls f := by
  induction ls with
  | nil => simp [sumList_nil]
  | cons x xs ih =>
    rw [sumList_cons, sumList_cons, ih, Nat.mul_add]

theorem sumList_mul_right {α : Type} (ls : List α) (f : α → Nat) (c : Nat) :
    sumList ls (fun x => f x * c) = sumList ls f * c := by
  induction ls with
  | nil => simp [sumList_nil]
  | cons x xs ih =>
    rw [sumList_cons, sumList_cons, ih, Nat.add_mul]

/-- A finite discrete probability distribution over `α`, given by a finite support list
    `domain` and integer weights `w` with positive total weight `totalW`. -/
structure FinDist (α : Type) where
  domain : List α
  nodup : domain.Nodup
  w : α → Nat
  totalPos : 0 < sumList domain w

def FinDist.totalW {α : Type} (D : FinDist α) : Nat :=
  sumList D.domain D.w

/-- Weighted sum $\sum_{x \in \mathrm{domain}} w(x) \cdot f(x) = W \cdot \mathbb{E}_{x \sim D}[f(x)]$. -/
def FinDist.weightedSum {α : Type} (D : FinDist α) (f : α → Nat) : Nat :=
  sumList D.domain (fun x => D.w x * f x)

/-! ## Section 2: Failure of Naive Expected Polynomial Time Under Squaring -/

/-- Counterexample distribution on `{0, 1}` representing a slice of size `2^n`:
    outcome `false` (all `2^n - 1` easy inputs) has weight `2^n - 1` and runtime `1`;
    outcome `true` (one hard input) has weight `1` and runtime `2^n`. -/
def naiveCounterDist (n : Nat) : FinDist Bool where
  domain := [false, true]
  nodup := by decide
  w := fun b => if b then 1 else 2 ^ n - 1
  totalPos := by
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    simp [sumList_cons, sumList_nil]

def naiveCounterTime (n : Nat) (b : Bool) : Nat :=
  if b then 2 ^ n else 1

/-- **Failure of Naive Expected Polynomial Time**:
    For every `n ≥ 1`, `naiveCounterTime n` has expected value strictly less than `2`
    ($\mathbb{E}[T] < 2$), yet its square has expected value strictly greater than `2^n`
    ($\mathbb{E}[T^2] > 2^n$). Thus naive expected polynomial time is not closed under
    quadratic slowdown! -/
theorem naive_exp_not_closed_under_squaring (n : Nat) (hn : 1 ≤ n) :
    (naiveCounterDist n).weightedSum (naiveCounterTime n) <
      2 * (naiveCounterDist n).totalW ∧
    2 ^ n * (naiveCounterDist n).totalW <
      (naiveCounterDist n).weightedSum (fun x => (naiveCounterTime n x) ^ 2) := by
  have h2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  have htot : (naiveCounterDist n).totalW = 2 ^ n := by
    simp [FinDist.totalW, naiveCounterDist, sumList_cons, sumList_nil]
    omega
  constructor
  · rw [htot]
    simp [FinDist.weightedSum, naiveCounterDist, naiveCounterTime, sumList_cons, sumList_nil]
    omega
  · rw [htot]
    simp [FinDist.weightedSum, naiveCounterDist, naiveCounterTime, sumList_cons, sumList_nil, Nat.pow_two]
    omega

/-! ## Section 3: Levin's Average Polynomial Time & Robustness Closure Theorems -/

/-- **Levin's Average Polynomial Time (`LevinAvgPoly`)**:
    Runtime `T` is Levin average-polynomial on distribution `D` with exponent `c ≥ 1`
    and expectation bound `B` iff there exists `f : α → Nat` (representing $\lceil T(x)^{1/c} \rceil$)
    such that `∀ x ∈ D.domain, T x ≤ (f x) ^ c` and `∑ w(x) · f(x) ≤ D.totalW · B`. -/
def LevinAvgPoly {α : Type} (D : FinDist α) (T : α → Nat) (c B : Nat) : Prop :=
  1 ≤ c ∧ ∃ f : α → Nat,
    (∀ x ∈ D.domain, T x ≤ (f x) ^ c) ∧
    D.weightedSum f ≤ D.totalW * B

/-- **Closure Under Polynomial Powers**:
    If `T` is Levin average-polynomial with parameters `(c, B)`, then for every `k ≥ 1`,
    `T^k` is Levin average-polynomial with parameters `(c * k, B)`. -/
theorem levin_closed_under_power {α : Type} (D : FinDist α) (T : α → Nat)
    (c B k : Nat) (hk : 1 ≤ k) (hT : LevinAvgPoly D T c B) :
    LevinAvgPoly D (fun x => (T x) ^ k) (c * k) B := by
  rcases hT with ⟨hc, f, hbound, hexp⟩
  refine ⟨Nat.mul_pos hc hk, f, ?_, hexp⟩
  intro x hx
  calc (T x) ^ k ≤ ((f x) ^ c) ^ k := Nat.pow_le_pow_left (hbound x hx) k
    _ = (f x) ^ (c * k) := (Nat.pow_mul (f x) c k).symm

private theorem pow_add_le_add_pow (a b c : Nat) (hc : 1 ≤ c) :
    a ^ c + b ^ c ≤ (a + b) ^ c := by
  induction c with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m' =>
      have h1 : a ^ (m' + 1) * a ≤ (a + b) ^ (m' + 1) * a :=
        Nat.mul_le_mul_right a (Nat.pow_le_pow_left (Nat.le_add_right a b) _)
      have h2 : b ^ (m' + 1) * b ≤ (a + b) ^ (m' + 1) * b :=
        Nat.mul_le_mul_right b (Nat.pow_le_pow_left (Nat.le_add_left b a) _)
      calc a ^ (m' + 2) + b ^ (m' + 2)
          = a ^ (m' + 1) * a + b ^ (m' + 1) * b := by rw [Nat.pow_succ a (m' + 1), Nat.pow_succ b (m' + 1)]
        _ ≤ (a + b) ^ (m' + 1) * a + (a + b) ^ (m' + 1) * b := Nat.add_le_add h1 h2
        _ = (a + b) ^ (m' + 1) * (a + b) := (Nat.mul_add ..).symm
        _ = (a + b) ^ (m' + 2) := (Nat.pow_succ ..).symm

private theorem le_pow_of_le_exp {a c₁ c₂ : Nat} (ha : 1 ≤ a) (hle : c₁ ≤ c₂) :
    a ^ c₁ ≤ a ^ c₂ :=
  Nat.pow_le_pow_right ha hle

/-- **Closure Under Addition**:
    If `T₁` has `(c₁, B₁)` and `T₂` has `(c₂, B₂)`, then `T₁ + T₂` is Levin
    average-polynomial with exponent `max c₁ c₂` and bound `B₁ + B₂ + 2`. -/
theorem levin_closed_under_add {α : Type} (D : FinDist α) (T₁ T₂ : α → Nat)
    (c₁ B₁ c₂ B₂ : Nat)
    (h₁ : LevinAvgPoly D T₁ c₁ B₁) (h₂ : LevinAvgPoly D T₂ c₂ B₂) :
    LevinAvgPoly D (fun x => T₁ x + T₂ x) (max c₁ c₂) (B₁ + B₂ + 2) := by
  rcases h₁ with ⟨hc₁, f₁, hb₁, he₁⟩
  rcases h₂ with ⟨hc₂, f₂, hb₂, he₂⟩
  let c := max c₁ c₂
  have hc : 1 ≤ c := Nat.le_trans hc₁ (Nat.le_max_left c₁ c₂)
  refine ⟨hc, fun x => (f₁ x + 1) + (f₂ x + 1), ?_, ?_⟩
  · intro x hx
    have h1 : T₁ x ≤ (f₁ x + 1) ^ c := by
      calc T₁ x ≤ (f₁ x) ^ c₁ := hb₁ x hx
        _ ≤ (f₁ x + 1) ^ c₁ := Nat.pow_le_pow_left (Nat.le_succ _) c₁
        _ ≤ (f₁ x + 1) ^ c := le_pow_of_le_exp (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_max_left _ _)
    have h2 : T₂ x ≤ (f₂ x + 1) ^ c := by
      calc T₂ x ≤ (f₂ x) ^ c₂ := hb₂ x hx
        _ ≤ (f₂ x + 1) ^ c₂ := Nat.pow_le_pow_left (Nat.le_succ _) c₂
        _ ≤ (f₂ x + 1) ^ c := le_pow_of_le_exp (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_max_right _ _)
    calc T₁ x + T₂ x ≤ (f₁ x + 1) ^ c + (f₂ x + 1) ^ c := Nat.add_le_add h1 h2
      _ ≤ ((f₁ x + 1) + (f₂ x + 1)) ^ c := pow_add_le_add_pow _ _ c hc
  · unfold FinDist.weightedSum at he₁ he₂ ⊢
    have hrew : sumList D.domain (fun x => D.w x * ((f₁ x + 1) + (f₂ x + 1))) =
        sumList D.domain (fun x => D.w x * f₁ x) +
        sumList D.domain (fun x => D.w x * f₂ x) +
        2 * D.totalW := by
      have hpoint : ∀ x, D.w x * ((f₁ x + 1) + (f₂ x + 1)) =
          (D.w x * f₁ x + D.w x * f₂ x) + 2 * D.w x := by
        intro x; rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
      have hsum : sumList D.domain (fun x => D.w x * ((f₁ x + 1) + (f₂ x + 1))) =
          sumList D.domain (fun x => (D.w x * f₁ x + D.w x * f₂ x) + 2 * D.w x) := by
        congr; funext x; exact hpoint x
      rw [hsum, sumList_add, sumList_add, sumList_mul_left]
      rfl
    rw [hrew, Nat.mul_add, Nat.mul_add]
    have h2w : 2 * D.totalW = D.totalW * 2 := Nat.mul_comm 2 D.totalW
    omega

/-- **Closure Under Multiplication**:
    If `T₁` has `(c₁, B₁)` and `T₂` has `(c₂, B₂)`, then `T₁ · T₂` is Levin
    average-polynomial with exponent `c₁ + c₂` and bound `B₁ + B₂`. -/
theorem levin_closed_under_mul {α : Type} (D : FinDist α) (T₁ T₂ : α → Nat)
    (c₁ B₁ c₂ B₂ : Nat)
    (h₁ : LevinAvgPoly D T₁ c₁ B₁) (h₂ : LevinAvgPoly D T₂ c₂ B₂) :
    LevinAvgPoly D (fun x => T₁ x * T₂ x) (c₁ + c₂) (B₁ + B₂) := by
  rcases h₁ with ⟨hc₁, f₁, hb₁, he₁⟩
  rcases h₂ with ⟨hc₂, f₂, hb₂, he₂⟩
  refine ⟨by omega, fun x => f₁ x + f₂ x, ?_, ?_⟩
  · intro x hx
    calc T₁ x * T₂ x ≤ (f₁ x) ^ c₁ * (f₂ x) ^ c₂ := Nat.mul_le_mul (hb₁ x hx) (hb₂ x hx)
      _ ≤ (f₁ x + f₂ x) ^ c₁ * (f₁ x + f₂ x) ^ c₂ :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
                       (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)
      _ = (f₁ x + f₂ x) ^ (c₁ + c₂) := (Nat.pow_add (f₁ x + f₂ x) c₁ c₂).symm
  · unfold FinDist.weightedSum at he₁ he₂ ⊢
    have hsum : sumList D.domain (fun x => D.w x * (f₁ x + f₂ x)) =
        sumList D.domain (fun x => D.w x * f₁ x) + sumList D.domain (fun x => D.w x * f₂ x) := by
      have : (fun x => D.w x * (f₁ x + f₂ x)) = (fun x => D.w x * f₁ x + D.w x * f₂ x) := by
        funext x; exact Nat.mul_add _ _ _
      rw [this, sumList_add]
    rw [hsum, Nat.mul_add]
    omega

/-! ## Section 4: Distributional Problems, Domination & Average-Case Reductions -/

/-- A distributional decision problem `(L, D)`. -/
structure DistProblem (α : Type) where
  L : α → Prop
  dist : FinDist α

/-- Pushforward weight of `D₁` onto `y` under `f`: `∑_{x ∈ D₁.domain, f x = y} D₁.w x`. -/
def pushforwardWeight {α β : Type} [DecidableEq β] (D₁ : FinDist α) (f : α → β) (y : β) : Nat :=
  sumList (D₁.domain.filter (fun x => f x == y)) D₁.w

/-- **Domination Condition (`DominatedBy`)**:
    The pushforward of `D₁` under `f` is `K`-dominated by `D₂`:
    1. `f` maps `D₁.domain` into `D₂.domain`, and
    2. For every `y ∈ D₂.domain`,
       $\Pr_{D_1}[f(x) = y] \le K \cdot \Pr_{D_2}[y]$,
       written in exact `Nat` as
       `D₂.totalW * pushforwardWeight D₁ f y ≤ K * D₁.totalW * D₂.w y`. -/
def DominatedBy {α β : Type} [DecidableEq β]
    (D₁ : FinDist α) (D₂ : FinDist β) (f : α → β) (K : Nat) : Prop :=
  (∀ x ∈ D₁.domain, f x ∈ D₂.domain) ∧
  (∀ y ∈ D₂.domain, D₂.totalW * pushforwardWeight D₁ f y ≤ K * D₁.totalW * D₂.w y)

/-- Partition identity: summing `w(x) * g(f x)` over `xs` equals summing
    `(∑_{x ∈ xs, f x = y} w(x)) * g(y)` over all `y ∈ ys` (assuming `ys` is nodup and
    contains `f(xs)`). -/
private theorem sumList_fiber_partition {α β : Type} [DecidableEq β]
    (f : α → β) (xs : List α) (ys : List β) (hnodup : ys.Nodup)
    (himg : ∀ x ∈ xs, f x ∈ ys) (w : α → Nat) (g : β → Nat) :
    sumList xs (fun x => w x * g (f x)) =
      sumList ys (fun y => sumList (xs.filter (fun x => f x == y)) w * g y) := by
  induction xs with
  | nil =>
    simp only [sumList_nil]
    symm
    induction ys with
    | nil => rfl
    | cons y ys' ihy =>
      rw [sumList_cons, List.filter_nil, sumList_nil, Nat.zero_mul, Nat.zero_add]
      exact ihy (List.nodup_cons.mp hnodup).2 (fun _ h => by cases h)
  | cons x xs ih =>
    rw [sumList_cons]
    have hx_mem : f x ∈ ys := himg x (List.mem_cons_self ..)
    have hxs_img : ∀ z ∈ xs, f z ∈ ys := fun z hz => himg z (List.mem_cons_of_mem _ hz)
    rw [ih hxs_img]
    -- Compare the RHS on `x :: xs` vs `xs`: only the unique `y = f x` changes by `+ w x * g (f x)`.
    have hdiff : ∀ (zs : List β), zs.Nodup →
        sumList zs (fun y => sumList ((x :: xs).filter (fun z => f z == y)) w * g y) =
          (if f x ∈ zs then w x * g (f x) else 0) +
          sumList zs (fun y => sumList (xs.filter (fun z => f z == y)) w * g y) := by
      intro zs
      induction zs with
      | nil => intro _; simp [sumList_nil]
      | cons y zs' ihz =>
        intro hnd
        obtain ⟨hnotmem, hnd'⟩ := List.nodup_cons.mp hnd
        rw [sumList_cons, sumList_cons, ihz hnd']
        by_cases hy : f x = y
        · subst hy
          simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, sumList_cons,
            Nat.add_mul, List.mem_cons, true_or, hnotmem]
          omega
        · have hbeq : (f x == y) = false := beq_false_of_ne hy
          simp only [List.filter_cons, hbeq, Bool.false_eq_true, ↓reduceIte,
            List.mem_cons, hy, false_or]
          omega
    rw [hdiff ys hnodup]
    simp [hx_mem]

/-- **Domination Expectation Transfer Lemma**:
    If `D₁` is `K`-dominated by `D₂` under `f`, then for every `g : β → Nat`,
    $\mathbb{E}_{x \sim D_1}[g(f(x))] \le K \cdot \mathbb{E}_{y \sim D_2}[g(y)]$,
    in exact `Nat`: `D₂.totalW * D₁.weightedSum (g ∘ f) ≤ K * D₁.totalW * D₂.weightedSum g`. -/
theorem dominated_expectation_transfer {α β : Type} [DecidableEq β]
    (D₁ : FinDist α) (D₂ : FinDist β) (f : α → β) (K : Nat)
    (hdom : DominatedBy D₁ D₂ f K) (g : β → Nat) :
    D₂.totalW * D₁.weightedSum (fun x => g (f x)) ≤ K * D₁.totalW * D₂.weightedSum g := by
  rcases hdom with ⟨himg, hpt⟩
  unfold FinDist.weightedSum
  rw [sumList_fiber_partition f D₁.domain D₂.domain D₂.nodup himg D₁.w g]
  rw [← sumList_mul_left, ← sumList_mul_left]
  apply sumList_le_sumList
  intro y hy
  have h1 : D₂.totalW * (pushforwardWeight D₁ f y * g y) =
      (D₂.totalW * pushforwardWeight D₁ f y) * g y := (Nat.mul_assoc ..).symm
  have h2 : K * D₁.totalW * (D₂.w y * g y) =
      (K * D₁.totalW * D₂.w y) * g y := (Nat.mul_assoc ..).symm
  change D₂.totalW * (pushforwardWeight D₁ f y * g y) ≤ K * D₁.totalW * (D₂.w y * g y)
  rw [h1, h2]
  exact Nat.mul_le_mul_right (g y) (hpt y hy)

/-- An average-case reduction from `P₁` to `P₂`: many-one correct, `K`-dominated,
    and computable in Levin average-polynomial time `T_f`. -/
structure AvgReduction {α β : Type} [DecidableEq β]
    (P₁ : DistProblem α) (P₂ : DistProblem β) (K c_f B_f : Nat) where
  f : α → β
  correct : ∀ x ∈ P₁.dist.domain, P₁.L x ↔ P₂.L (f x)
  dominated : DominatedBy P₁.dist P₂.dist f K
  T_f : α → Nat
  time_avgP : LevinAvgPoly P₁.dist T_f c_f B_f

/-- **Closure of Levin AvgP under Average-Case Reductions**:
    If `P₁` average-case reduces to `P₂` with domination factor `K` and reduction time
    `T_f ∈ AvgP(c_f, B_f)`, and `P₂` is decidable in Levin average-polynomial time
    `T₂ ∈ AvgP(c₂, B₂)`, then `P₁` is decidable in Levin average-polynomial time
    `T_f(x) + T₂(f(x))` with parameters `(max c_f c₂, B_f + K * B₂ + 2)`. -/
theorem avgReduction_preserves_levinAvgPoly {α β : Type} [DecidableEq β]
    {P₁ : DistProblem α} {P₂ : DistProblem β} {K c_f B_f c₂ B₂ : Nat}
    (red : AvgReduction P₁ P₂ K c_f B_f)
    (T₂ : β → Nat) (hT₂ : LevinAvgPoly P₂.dist T₂ c₂ B₂) :
    LevinAvgPoly P₁.dist (fun x => red.T_f x + T₂ (red.f x)) (max c_f c₂) (B_f + K * B₂ + 2) := by
  have hcomp : LevinAvgPoly P₁.dist (fun x => T₂ (red.f x)) c₂ (K * B₂) := by
    rcases hT₂ with ⟨hc₂, g, hgb, hge⟩
    refine ⟨hc₂, fun x => g (red.f x), ?_, ?_⟩
    · intro x hx
      exact hgb (red.f x) (red.dominated.1 x hx)
    · have htr := dominated_expectation_transfer P₁.dist P₂.dist red.f K red.dominated g
      have htot2 : 0 < P₂.dist.totalW := P₂.dist.totalPos
      have hmul : P₂.dist.totalW * P₁.dist.weightedSum (fun x => g (red.f x)) ≤
          P₂.dist.totalW * (P₁.dist.totalW * (K * B₂)) := by
        calc P₂.dist.totalW * P₁.dist.weightedSum (fun x => g (red.f x))
            ≤ K * P₁.dist.totalW * P₂.dist.weightedSum g := htr
          _ ≤ K * P₁.dist.totalW * (P₂.dist.totalW * B₂) := Nat.mul_le_mul_left _ hge
          _ = P₂.dist.totalW * (P₁.dist.totalW * (K * B₂)) := by
            ac_rfl
      exact Nat.le_of_mul_le_mul_left hmul htot2
  exact levin_closed_under_add P₁.dist red.T_f (fun x => T₂ (red.f x))
    c_f B_f c₂ (K * B₂) red.time_avgP hcomp

/-- **Transitivity of Domination**:
    If `D₁` is `K₁`-dominated by `D₂` via `f` and `D₂` is `K₂`-dominated by `D₃` via `g`,
    then `D₁` is `(K₁ * K₂)`-dominated by `D₃` via `g ∘ f`. -/
theorem domination_trans {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (D₁ : FinDist α) (D₂ : FinDist β) (D₃ : FinDist γ)
    (f : α → β) (g : β → γ) (K₁ K₂ : Nat)
    (h12 : DominatedBy D₁ D₂ f K₁) (h23 : DominatedBy D₂ D₃ g K₂) :
    DominatedBy D₁ D₃ (fun x => g (f x)) (K₁ * K₂) := by
  refine ⟨fun x hx => h23.1 (f x) (h12.1 x hx), ?_⟩
  intro z hz
  -- Apply expectation transfer to the indicator function `ind z y = if g y == z then 1 else 0`
  let ind : β → Nat := fun y => if g y == z then 1 else 0
  have htr := dominated_expectation_transfer D₁ D₂ f K₁ h12 ind
  have hL : D₁.weightedSum (fun x => ind (f x)) = pushforwardWeight D₁ (fun x => g (f x)) z := by
    unfold FinDist.weightedSum pushforwardWeight ind
    induction D₁.domain with
    | nil => rfl
    | cons x xs ih =>
      rw [sumList_cons, List.filter_cons]
      cases h : (g (f x) == z)
      · simp only [h, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.zero_add]; exact ih
      · simp only [h, ↓reduceIte, Nat.mul_one, sumList_cons]; exact congrArg _ ih
  have hR : D₂.weightedSum ind = pushforwardWeight D₂ g z := by
    unfold FinDist.weightedSum pushforwardWeight ind
    induction D₂.domain with
    | nil => rfl
    | cons y ys ih =>
      rw [sumList_cons, List.filter_cons]
      cases h : (g y == z)
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.zero_add]; exact ih
      · simp only [↓reduceIte, Nat.mul_one, sumList_cons]; exact congrArg _ ih
  rw [hL, hR] at htr
  have h23z := h23.2 z hz
  have htot2 : 0 < D₂.totalW := D₂.totalPos
  have hmul : D₂.totalW * (D₃.totalW * pushforwardWeight D₁ (fun x => g (f x)) z) ≤
      D₂.totalW * (K₁ * K₂ * D₁.totalW * D₃.w z) := by
    calc D₂.totalW * (D₃.totalW * pushforwardWeight D₁ (fun x => g (f x)) z)
        = D₃.totalW * (D₂.totalW * pushforwardWeight D₁ (fun x => g (f x)) z) := by ac_rfl
      _ ≤ D₃.totalW * (K₁ * D₁.totalW * pushforwardWeight D₂ g z) := Nat.mul_le_mul_left _ htr
      _ = K₁ * D₁.totalW * (D₃.totalW * pushforwardWeight D₂ g z) := by ac_rfl
      _ ≤ K₁ * D₁.totalW * (K₂ * D₂.totalW * D₃.w z) := Nat.mul_le_mul_left _ h23z
      _ = D₂.totalW * (K₁ * K₂ * D₁.totalW * D₃.w z) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left hmul htot2

/-- **Transitivity of Average-Case Reductions**:
    Average-case reductions compose, preserving correctness, domination, and
    Levin average-polynomial computability. -/
theorem avgReduction_trans {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    {P₁ : DistProblem α} {P₂ : DistProblem β} {P₃ : DistProblem γ}
    {K₁ c₁ B₁ K₂ c₂ B₂ : Nat}
    (r12 : AvgReduction P₁ P₂ K₁ c₁ B₁)
    (r23 : AvgReduction P₂ P₃ K₂ c₂ B₂) :
    Nonempty (AvgReduction P₁ P₃ (K₁ * K₂) (max c₁ c₂) (B₁ + K₁ * B₂ + 2)) := by
  refine ⟨{
    f := fun x => r23.f (r12.f x)
    correct := fun x hx => (r12.correct x hx).trans (r23.correct (r12.f x) (r12.dominated.1 x hx))
    dominated := domination_trans P₁.dist P₂.dist P₃.dist r12.f r23.f K₁ K₂ r12.dominated r23.dominated
    T_f := fun x => r12.T_f x + r23.T_f (r12.f x)
    time_avgP := avgReduction_preserves_levinAvgPoly r12 r23.T_f r23.time_avgP
  }⟩

end ComplexityTheory.AverageCaseLevin

#print axioms ComplexityTheory.AverageCaseLevin.naive_exp_not_closed_under_squaring
#print axioms ComplexityTheory.AverageCaseLevin.levin_closed_under_power
#print axioms ComplexityTheory.AverageCaseLevin.levin_closed_under_add
#print axioms ComplexityTheory.AverageCaseLevin.levin_closed_under_mul
#print axioms ComplexityTheory.AverageCaseLevin.dominated_expectation_transfer
#print axioms ComplexityTheory.AverageCaseLevin.avgReduction_preserves_levinAvgPoly
#print axioms ComplexityTheory.AverageCaseLevin.domination_trans
#print axioms ComplexityTheory.AverageCaseLevin.avgReduction_trans
