/-!
# Theorem 185: Constant-Depth Threshold Circuits (TC⁰) — Symmetric Functions & PARITY

## Formalized Results
1. `exactWeight_tc0_correct`: The exact-Hamming-weight predicate `[|x| = k]` is computed by
   a depth-2 threshold circuit with 2 first-layer threshold gates.
2. `parity_tc0_correct`: `PARITY_n` is computed by a depth-2 `TC⁰` circuit with `n`
   first-layer threshold gates (`∑_{k=1}^n (-1)^{k-1} [|x| ≥ k] ≥ 1`).
3. `symmetric_tc0_correct`: Every symmetric Boolean function `f(x) = g(|x|)` is computed
   by a depth-2 `TC⁰` circuit with `2 * (n + 1)` first-layer threshold gates (and in fact
   `n + 1` threshold gates via the discrete-derivative representation `g(0) + ∑_{k=1}^n (g(k) - g(k-1)) [|x| ≥ k] ≥ 1`).
-/

namespace ComplexityTheory.TC0ThresholdCircuits

/-- Integer sum over `Fin n`. -/
def sumFin {n : Nat} (f : Fin n → Int) : Int :=
  (List.finRange n).foldl (fun acc i => acc + f i) 0

/-- Convert `Bool` to `{0, 1} ⊆ Int`. -/
def b2i (b : Bool) : Int := if b then 1 else 0

/-- Hamming weight `|x|` of an `n`-bit string as a `Nat`. -/
def hammingWeight {n : Nat} (x : Fin n → Bool) : Nat :=
  (List.finRange n).countP x

/-- A linear threshold gate: outputs `true` iff `∑_i w_i * x_i ≥ θ`. -/
structure ThreshGate (n : Nat) where
  weights : Fin n → Int
  threshold : Int

/-- Evaluate a threshold gate on `x : Fin n → Bool`. -/
def evalGate {n : Nat} (g : ThreshGate n) (x : Fin n → Bool) : Bool :=
  decide (g.threshold ≤ sumFin (fun i => g.weights i * b2i (x i)))

/-- A depth-2 threshold circuit (`TC⁰` depth 2) with `m` layer-1 gates and 1 output gate. -/
structure Depth2TC0 (n m : Nat) where
  layer1 : Fin m → ThreshGate n
  output : ThreshGate m

/-- Evaluate a depth-2 `TC⁰` circuit on input `x : Fin n → Bool`. -/
def evalDepth2 {n m : Nat} (C : Depth2TC0 n m) (x : Fin n → Bool) : Bool :=
  evalGate C.output (fun j => evalGate (C.layer1 j) x)

/-! ### Helper lemmas for `sumFin` and `hammingWeight` -/

private theorem foldl_add_shift {α : Type} (l : List α) (f : α → Int) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih (init + f a), ih (0 + f a)]
    omega

private theorem sumFin_ones_eq_weight {n : Nat} (x : Fin n → Bool) :
    sumFin (fun i => 1 * b2i (x i)) = (hammingWeight x : Int) := by
  unfold sumFin hammingWeight
  induction (List.finRange n) with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.countP_cons]
    rw [foldl_add_shift t, ih]
    cases x a <;> simp [b2i] <;> omega

private theorem sumFin_neg_ones_eq_neg_weight {n : Nat} (x : Fin n → Bool) :
    sumFin (fun i => (-1 : Int) * b2i (x i)) = -(hammingWeight x : Int) := by
  unfold sumFin hammingWeight
  induction (List.finRange n) with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.countP_cons]
    rw [foldl_add_shift t, ih]
    cases x a <;> simp [b2i] <;> omega

/-- Threshold gate `[|x| ≥ k]`. -/
def atLeastGate (n : Nat) (k : Int) : ThreshGate n :=
  ⟨fun _ => 1, k⟩

/-- Threshold gate `[|x| ≤ k]`. -/
def atMostGate (n : Nat) (k : Int) : ThreshGate n :=
  ⟨fun _ => -1, -k⟩

theorem eval_atLeastGate {n : Nat} (k : Nat) (x : Fin n → Bool) :
    evalGate (atLeastGate n k) x = decide (k ≤ hammingWeight x) := by
  simp only [evalGate, atLeastGate, sumFin_ones_eq_weight]
  cases h : decide (k ≤ hammingWeight x)
  · simp only [decide_eq_false_iff_not] at h ⊢; omega
  · simp only [decide_eq_true_eq] at h ⊢; omega

theorem eval_atMostGate {n : Nat} (k : Nat) (x : Fin n → Bool) :
    evalGate (atMostGate n k) x = decide (hammingWeight x ≤ k) := by
  simp only [evalGate, atMostGate, sumFin_neg_ones_eq_neg_weight]
  cases h : decide (hammingWeight x ≤ k)
  · simp only [decide_eq_false_iff_not] at h ⊢; omega
  · simp only [decide_eq_true_eq] at h ⊢; omega

/-! ### 1. Exact-Weight Gate `[|x| = k]` in Depth-2 `TC⁰` (Size 2) -/

def exactWeightCircuit (n k : Nat) : Depth2TC0 n 2 where
  layer1 := fun j => if j.val = 0 then atLeastGate n k else atMostGate n k
  output := ⟨fun _ => 1, 2⟩

/-- **Theorem 185a (Exact Hamming Weight in Depth-2 `TC⁰`)**:
    `exactWeightCircuit n k` computes `[|x| = k]` with only 2 layer-1 threshold gates. -/
theorem exactWeight_tc0_correct {n : Nat} (k : Nat) (x : Fin n → Bool) :
    evalDepth2 (exactWeightCircuit n k) x = decide (hammingWeight x = k) := by
  have hsum : sumFin (fun j : Fin 2 => (exactWeightCircuit n k).output.weights j *
      b2i (evalGate ((exactWeightCircuit n k).layer1 j) x)) =
      b2i (decide (k ≤ hammingWeight x)) + b2i (decide (hammingWeight x ≤ k)) := by
    unfold sumFin
    have hfr : List.finRange 2 = [⟨0, by decide⟩, ⟨1, by decide⟩] := rfl
    rw [hfr]
    simp only [List.foldl_cons, List.foldl_nil, exactWeightCircuit, ite_true,
      show (1 : Nat) ≠ 0 by decide, ite_false, eval_atLeastGate, eval_atMostGate]
    omega
  change decide (2 ≤ sumFin (fun j : Fin 2 => (exactWeightCircuit n k).output.weights j *
      b2i (evalGate ((exactWeightCircuit n k).layer1 j) x))) = decide (hammingWeight x = k)
  rw [hsum]
  by_cases h1 : k ≤ hammingWeight x <;> by_cases h2 : hammingWeight x ≤ k
  · have heq : hammingWeight x = k := by omega
    simp [heq, b2i]
  · have hne : hammingWeight x ≠ k := by omega
    simp [h1, h2, hne, b2i]
  · have hne : hammingWeight x ≠ k := by omega
    simp [h1, h2, hne, b2i]
  · omega

/-! ### 2. Telescoping Sum for Any Symmetric Function in Depth-2 `TC⁰` -/

/-- Recursive sum `∑_{j=0}^{m-1} f j` (easier for induction on `m`). -/
private def sumUpTo : (m : Nat) → (Fin m → Int) → Int
  | 0, _ => 0
  | m + 1, f => sumUpTo m (fun j => f ⟨j.val, by omega⟩) + f ⟨m, Nat.lt_succ_self m⟩

private theorem finRange_succ_last (m : Nat) :
    List.finRange (m + 1) = (List.finRange m).map (fun j => (⟨j.val, by omega⟩ : Fin (m + 1))) ++ [⟨m, Nat.lt_succ_self m⟩] := by
  apply List.ext_getElem
  · simp [List.length_finRange]
  · intro i h1 h2
    simp only [List.getElem_finRange]
    by_cases hi : i < m
    · rw [List.getElem_append_left (by simp [List.length_finRange]; omega)]
      simp [List.getElem_map, List.getElem_finRange]
    · have him : i = m := by simp [List.length_finRange] at h1; omega
      subst him
      rw [List.getElem_append_right (by simp [List.length_finRange])]
      simp [List.length_finRange]

private theorem sumFin_eq_sumUpTo {m : Nat} (f : Fin m → Int) :
    sumFin f = sumUpTo m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold sumFin
    rw [finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hmap : ∀ (l : List (Fin m)) (init : Int),
        (l.map (fun j => (⟨j.val, by omega⟩ : Fin (m + 1)))).foldl (fun acc i => acc + f i) init =
        l.foldl (fun acc j => acc + f ⟨j.val, by omega⟩) init := by
      intro l
      induction l with
      | nil => intro init; rfl
      | cons a t iht => intro init; simp only [List.map_cons, List.foldl_cons]; exact iht _
    rw [hmap, ← sumFin, ih]
    rfl

private theorem sumUpTo_congr : ∀ m (f₁ f₂ : Fin m → Int), (∀ j, f₁ j = f₂ j) → sumUpTo m f₁ = sumUpTo m f₂ := by
  intro m
  induction m with
  | zero => intros; rfl
  | succ m ihm =>
    intro f₁ f₂ hf
    simp only [sumUpTo]
    rw [ihm (fun j => f₁ ⟨j.val, by omega⟩) (fun j => f₂ ⟨j.val, by omega⟩) (fun j => hf _), hf _]

/-- Discrete telescoping identity:
    `∑_{k=1}^{n} (g k - g (k - 1)) * [k ≤ w] = g w - g 0` for all `w ≤ n`. -/
private theorem telescope_step_sum' (g : Nat → Int) :
    ∀ n w, w ≤ n →
      sumUpTo n (fun j => (g (j.val + 1) - g j.val) * b2i (decide (j.val + 1 ≤ w))) = g w - g 0 := by
  intro n
  induction n with
  | zero =>
    intro w hw
    have : w = 0 := by omega
    subst this
    simp [sumUpTo]
  | succ n ih =>
    intro w hw
    simp only [sumUpTo]
    by_cases hle : w ≤ n
    · have hnot : ¬ (n + 1 ≤ w) := by omega
      simp only [decide_eq_false hnot, b2i, Bool.false_eq_true, ite_false, Int.mul_zero, Int.add_zero]
      exact ih w hle
    · have hwn : w = n + 1 := by omega
      subst hwn
      have hterm : b2i (decide (n + 1 ≤ n + 1)) = 1 := by simp [b2i]
      rw [hterm, Int.mul_one]
      have hprev : sumUpTo n (fun j => (g (j.val + 1) - g j.val) * b2i (decide (j.val + 1 ≤ n + 1))) =
          sumUpTo n (fun j => (g (j.val + 1) - g j.val) * b2i (decide (j.val + 1 ≤ n))) := by
        apply sumUpTo_congr
        intro j
        have h1 : j.val + 1 ≤ n + 1 := by omega
        have h2 : j.val + 1 ≤ n := by omega
        simp [h1, h2]
      rw [hprev, ih n (Nat.le_refl n)]
      omega

/-- Depth-2 `TC⁰` circuit computing any symmetric Boolean function `f(x) = g(|x|)`
    using `n` first-layer threshold gates `[|x| ≥ 1], ..., [|x| ≥ n]`. -/
def symmetricTC0 (n : Nat) (g : Nat → Bool) : Depth2TC0 n n where
  layer1 := fun j => atLeastGate n (↑(j.val + 1))
  output := ⟨fun j => b2i (g (j.val + 1)) - b2i (g j.val), 1 - b2i (g 0)⟩

/-- **Theorem 185b (All Symmetric Functions in Depth-2 `TC⁰`)**:
    For every `g : Nat → Bool`, `symmetricTC0 n g` computes `g (hammingWeight x)`
    with only `n` layer-1 threshold gates. -/
theorem symmetric_tc0_correct {n : Nat} (g : Nat → Bool) (x : Fin n → Bool) :
    evalDepth2 (symmetricTC0 n g) x = g (hammingWeight x) := by
  have hw_le : hammingWeight x ≤ n := by
    have h1 : (List.finRange n).countP x ≤ (List.finRange n).length := List.countP_le_length
    simpa [hammingWeight, List.length_finRange] using h1
  unfold evalDepth2
  simp only [symmetricTC0]
  change decide (1 - b2i (g 0) ≤ sumFin (fun j => (b2i (g (j.val + 1)) - b2i (g j.val)) *
      b2i (evalGate (atLeastGate n (↑(j.val + 1))) x))) = g (hammingWeight x)
  rw [sumFin_eq_sumUpTo]
  have heval : sumUpTo n (fun j => (b2i (g (j.val + 1)) - b2i (g j.val)) *
      b2i (evalGate (atLeastGate n (↑(j.val + 1))) x)) =
    sumUpTo n (fun j => (b2i (g (j.val + 1)) - b2i (g j.val)) *
      b2i (decide (j.val + 1 ≤ hammingWeight x))) := by
    apply sumUpTo_congr
    intro j
    rw [eval_atLeastGate]
  rw [heval, telescope_step_sum' (fun k => b2i (g k)) n (hammingWeight x) hw_le]
  cases g (hammingWeight x) <;> cases g 0 <;> simp [b2i]

/-- `PARITY_n` as a symmetric function: `hammingWeight x % 2 == 1`. -/
def parityFn {n : Nat} (x : Fin n → Bool) : Bool :=
  decide (hammingWeight x % 2 = 1)

/-- Explicit depth-2 `TC⁰` circuit for `PARITY_n` (size `n + 1` gates total). -/
def parityTC0 (n : Nat) : Depth2TC0 n n :=
  symmetricTC0 n (fun k => decide (k % 2 = 1))

/-- **Theorem 185c (`PARITY ∈ TC⁰` at Depth 2)**:
    `parityTC0 n` computes `PARITY_n` with `n` layer-1 threshold gates and 1 output gate. -/
theorem parity_tc0_correct {n : Nat} (x : Fin n → Bool) :
    evalDepth2 (parityTC0 n) x = parityFn x :=
  symmetric_tc0_correct (fun k => decide (k % 2 = 1)) x

#print axioms exactWeight_tc0_correct
#print axioms symmetric_tc0_correct
#print axioms parity_tc0_correct

end ComplexityTheory.TC0ThresholdCircuits
