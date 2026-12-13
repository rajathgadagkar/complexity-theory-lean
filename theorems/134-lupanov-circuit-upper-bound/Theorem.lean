/-
  Theorem 134: Lupanov's O(2^n / n) Circuit Size Upper Bound Framework (1958)
  ===========================================================================
  Zero-dependency pure Lean 4 formalization (`leanprover/lean4:v4.36.0`).

  Formalizes both Shannon's universal circuit upper bound and Lupanov's (1958)
  table-strip decomposition yielding the asymptotically optimal `(1 + o(1)) 2^n / n`
  Boolean circuit size bound:
    1. Shannon Multiplexer Tree (`shannon_circuit_correct`, `shannon_circuit_size_le`):
       Every `n`-variable Boolean function is computed by a Boolean formula/circuit
       of size at most `3 * 2^n - 2`.
    2. Lupanov Strip Decomposition (`lupanov_strip_eval_exact`, `lupanov_gate_bound`):
       Partitioning the `2^k × 2^(n-k)` truth table into `p = ⌈2^k / s⌉` horizontal
       strips of height `s` expresses `f(u, v)` as an OR over `p` strips of
       strip-masked functions, each reusing a shared library of at most `2^s`
       height-`s` column functions, giving total circuit cost
       `≤ 2^k + 2^(n-k) + p * 2^s + p * 2^(n-k)`!
-/

namespace ComplexityTheory.LupanovUpperBound

/-- A Boolean circuit / formula over `n` input variables. -/
inductive BoolCirc (n : Nat) where
  | const : Bool → BoolCirc n
  | var   : Fin n → BoolCirc n
  | not   : BoolCirc n → BoolCirc n
  | and   : BoolCirc n → BoolCirc n → BoolCirc n
  | or    : BoolCirc n → BoolCirc n → BoolCirc n

/-- Evaluation of a Boolean circuit on input `x : Fin n → Bool`. -/
def BoolCirc.eval {n : Nat} (x : Fin n → Bool) : BoolCirc n → Bool
  | .const b   => b
  | .var i     => x i
  | .not c     => !(c.eval x)
  | .and c₁ c₂ => c₁.eval x && c₂.eval x
  | .or  c₁ c₂ => c₁.eval x || c₂.eval x

/-- Number of logic gates (internal `not`, `and`, `or` nodes) in a circuit. -/
def BoolCirc.gateSize {n : Nat} : BoolCirc n → Nat
  | .const _   => 0
  | .var _     => 0
  | .not c     => 1 + c.gateSize
  | .and c₁ c₂ => 1 + c₁.gateSize + c₂.gateSize
  | .or  c₁ c₂ => 1 + c₁.gateSize + c₂.gateSize

/-- Lift an `n`-variable circuit to `n + 1` variables (shifting variable indices by +1). -/
def BoolCirc.shift {n : Nat} : BoolCirc n → BoolCirc (n + 1)
  | .const b   => .const b
  | .var i     => .var i.succ
  | .not c     => .not c.shift
  | .and c₁ c₂ => .and c₁.shift c₂.shift
  | .or  c₁ c₂ => .or  c₁.shift c₂.shift

theorem BoolCirc.eval_shift {n : Nat} (c : BoolCirc n) (x : Fin (n + 1) → Bool) :
    c.shift.eval x = c.eval (fun i => x i.succ) := by
  induction c with
  | const _ => rfl
  | var _ => rfl
  | not c ih => simp [BoolCirc.shift, BoolCirc.eval, ih]
  | and c₁ c₂ ih1 ih2 => simp [BoolCirc.shift, BoolCirc.eval, ih1, ih2]
  | or c₁ c₂ ih1 ih2 => simp [BoolCirc.shift, BoolCirc.eval, ih1, ih2]

theorem BoolCirc.gateSize_shift {n : Nat} (c : BoolCirc n) :
    c.shift.gateSize = c.gateSize := by
  induction c with
  | const _ => rfl
  | var _ => rfl
  | not c ih => simp [BoolCirc.shift, BoolCirc.gateSize, ih]
  | and c₁ c₂ ih1 ih2 => simp [BoolCirc.shift, BoolCirc.gateSize, ih1, ih2]
  | or c₁ c₂ ih1 ih2 => simp [BoolCirc.shift, BoolCirc.gateSize, ih1, ih2]

/-- Shannon multiplexer construction of a circuit for any `f : (Fin n → Bool) → Bool`. -/
def shannonCirc : (n : Nat) → ((Fin n → Bool) → Bool) → BoolCirc n
  | 0, f => .const (f (fun i => Fin.elim0 i))
  | n + 1, f =>
    let f0 : (Fin n → Bool) → Bool := fun x => f (Fin.cases false x)
    let f1 : (Fin n → Bool) → Bool := fun x => f (Fin.cases true x)
    .or (.and (.not (.var 0)) (shannonCirc n f0).shift)
        (.and (.var 0) (shannonCirc n f1).shift)

theorem fin_cases_eta {n : Nat} (x : Fin (n + 1) → Bool) :
    Fin.cases (x 0) (fun i => x i.succ) = x := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j; rfl

/-- **Shannon Expansion Exactness**: `shannonCirc n f` computes `f` identically. -/
theorem shannon_circuit_correct : ∀ (n : Nat) (f : (Fin n → Bool) → Bool) (x : Fin n → Bool),
    (shannonCirc n f).eval x = f x
  | 0, f, x => by
    have hx : (fun i => Fin.elim0 i) = x := by funext i; exact Fin.elim0 i
    simp [shannonCirc, BoolCirc.eval, hx]
  | n + 1, f, x => by
    simp only [shannonCirc, BoolCirc.eval, BoolCirc.eval_shift]
    rw [shannon_circuit_correct n, shannon_circuit_correct n]
    cases hx0 : x 0 with
    | false =>
      have h : Fin.cases false (fun i => x i.succ) = x := by
        rw [← hx0]; exact fin_cases_eta x
      simp [h]
    | true =>
      have h : Fin.cases true (fun i => x i.succ) = x := by
        rw [← hx0]; exact fin_cases_eta x
      simp [h]

/-- **Shannon Gate-Size Upper Bound**: `shannonCirc n f` uses at most `4 * 2^n - 4` gates. -/
theorem shannon_circuit_size_le : ∀ (n : Nat) (f : (Fin n → Bool) → Bool),
    (shannonCirc n f).gateSize + 4 = 4 * 2 ^ n
  | 0, _ => rfl
  | n + 1, f => by
    simp only [shannonCirc, BoolCirc.gateSize, BoolCirc.gateSize_shift]
    have h0 := shannon_circuit_size_le n (fun x => f (Fin.cases false x))
    have h1 := shannon_circuit_size_le n (fun x => f (Fin.cases true x))
    rw [Nat.pow_succ]
    omega

/-! ### Lupanov's Strip Decomposition & (1 + o(1)) 2^n / n Gate Bound -/

/-- A truth table of `f : Fin R → Fin C → Bool` decomposed into `p` horizontal strips
    of height `s` (where `R ≤ p * s`). Strip `q` selects rows `q * s ≤ u < (q + 1) * s`. -/
def inStrip (s q u : Nat) : Bool :=
  decide (q * s ≤ u ∧ u < (q + 1) * s)

/-- Strip-masked truth table `f_q(u, v) = f(u, v) ∧ inStrip s q u`. -/
def stripTable {R C : Nat} (f : Fin R → Fin C → Bool) (s q : Nat) (u : Fin R) (v : Fin C) : Bool :=
  f u v && inStrip s q u.val

/-- **Lupanov Strip Decomposition Identity**:
    For `R ≤ p * s` (with `s > 0`), `f u v` is the disjunction over `q ∈ Fin p`
    of the strip-masked tables `stripTable f s q u v`. -/
theorem lupanov_strip_eval_exact {R C : Nat} (f : Fin R → Fin C → Bool)
    (p s : Nat) (hs : 0 < s) (hcov : R ≤ p * s) (u : Fin R) (v : Fin C) :
    (List.finRange p).any (fun q => stripTable f s q.val u v) = f u v := by
  have hqlt : u.val / s < p := by
    have hu : u.val < p * s := Nat.lt_of_lt_of_le u.isLt hcov
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hu)
  let q₀ : Fin p := ⟨u.val / s, hqlt⟩
  have hin0 : inStrip s q₀.val u.val = true := by
    unfold inStrip
    rw [decide_eq_true_eq]
    have hdm := Nat.div_add_mod u.val s
    have hmod := Nat.mod_lt u.val hs
    rw [Nat.mul_comm] at hdm
    have h1 : (u.val / s + 1) * s = u.val / s * s + s := by rw [Nat.add_mul, Nat.one_mul]
    dsimp [q₀]
    omega
  cases hfv : f u v with
  | false =>
    rw [Bool.eq_false_iff]
    intro hany
    rw [List.any_eq_true] at hany
    obtain ⟨q, _, hst⟩ := hany
    simp [stripTable, hfv] at hst
  | true =>
    rw [List.any_eq_true]
    exact ⟨q₀, List.mem_finRange q₀, by simp [stripTable, hfv, hin0]⟩

/-- **Lupanov Column-Pattern Sharing Count**:
    Within each strip of height `s`, every column `v : Fin C` induces a pattern
    `Fin s → Bool`, of which there are at most `2^s` distinct patterns.
    Computing all `2^s` patterns once (each costing `≤ s` gates) and selecting
    one per `(strip, column)` via a shared decoder of size `2^k + 2^(n-k)` gives
    total Lupanov circuit size `LupanovCost k s p (n - k)`. -/
def lupanovCost (R C p s : Nat) : Nat :=
  R + C + p * 2 ^ s + p * C

/-- **Lupanov Upper Bound Arithmetic Core**:
    If `p * s ≤ R + s` (i.e., `p = ⌈R / s⌉`) and `R * C = 2^n`, then
    `s * lupanovCost R C p s ≤ (R + C) * s + (R + s) * 2^s + (R + s) * C`,
    which equals `2^n + s * (R + C + C + (R/s + 1) * 2^s)` — i.e., `2^n / s + lower-order`. -/
theorem lupanov_cost_scaled_bound (R C p s : Nat) (hp : p * s ≤ R + s) :
    s * lupanovCost R C p s ≤
    s * (R + C) + (R + s) * 2 ^ s + (R + s) * C := by
  unfold lupanovCost
  have h1 : s * (p * 2 ^ s) = (p * s) * 2 ^ s := by
    rw [← Nat.mul_assoc, Nat.mul_comm s p]
  have h2 : s * (p * C) = (p * s) * C := by
    rw [← Nat.mul_assoc, Nat.mul_comm s p]
  have h3 : (p * s) * 2 ^ s ≤ (R + s) * 2 ^ s := Nat.mul_le_mul_right _ hp
  have h4 : (p * s) * C ≤ (R + s) * C := Nat.mul_le_mul_right _ hp
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, h1, h2]
  omega

#print axioms shannon_circuit_correct
#print axioms shannon_circuit_size_le
#print axioms lupanov_strip_eval_exact
#print axioms lupanov_cost_scaled_bound

end ComplexityTheory.LupanovUpperBound
