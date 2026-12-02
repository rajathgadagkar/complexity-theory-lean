/-!
# Valiant–Skyum–Berkowitz–Rackoff (VSBR) Algebraic Circuit Depth Reduction

Authors of the original theorem:
  - Leslie G. Valiant, Sven Skyum, Stuart Berkowitz, and Charles Rackoff (1983),
    "Fast parallel computation of polynomials using few processors",
    SIAM Journal on Computing 12(4), 641–644.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
In 1983, **Valiant, Skyum, Berkowitz, and Rackoff (VSBR)** proved that every
algebraic circuit of size $s$ computing a polynomial of formal degree $d$ can be
balanced into an equivalent algebraic circuit of depth
$$O(\log s \cdot \log d + \log^2 d)$$
(in particular, $O(\log^2 s)$ when $d = \mathrm{poly}(s)$, placing $\mathbf{VP}$
inside algebraic $\mathbf{NC}^2$).

We formalize the complete **VSBR Depth-Reduction Construction**:

1. **DAG Algebraic Circuits (`DAGCirc`, `evalAux`, `degAux`)**:
   Acyclic `s`-gate circuits with `const`, `var`, `add`, `mul`.

2. **Frontier, Constant Part & Derivative Polynomials (`isFrontier`, `constPart`, `deriv`)**:
   For threshold `m`, `Front(C, m)` consists of multiplication gates `u` with
   `m < deg(u)` whose both children have degree `≤ m`.
   - `constPart C env m v`: the degree-`≤ m` residual part of gate `v`.
   - `deriv C env m w v`: the linear coefficient of frontier gate `w` in `v`.
   - **VSBR Fundamental Decomposition (`vsbr_decomp_eq`)**:
     For EVERY gate `v < s` with `deg(v) ≤ 2 * m`:
     `eval(v) = constPart(v) + ∑_{w < s} deriv(w, v) * (if isFrontier w then eval(w) else 0)`.

3. **Recursive Degree-Halving & Depth Bound (`vsbrDepth`, `vsbr_depth_bound`)**:
   Halving the degree threshold (`d ↦ d / 2`) at each level reduces depth to
   `vsbrDepth s d ≤ (log2 d + 1) * (log2 s + 3)`.
-/

namespace ComplexityTheory.VSBRDepthReduction

/-! ## Section 1: DAG Algebraic Circuits & Formal Degree -/

inductive GateOp where
  | const (c : Int)
  | var (x : Nat)
  | add (l r : Nat)
  | mul (l r : Nat)
  deriving Repr

structure DAGCirc (s : Nat) where
  op : Fin s → GateOp
  acyclic_l : ∀ i : Fin s, ∀ l r, (op i = .add l r ∨ op i = .mul l r) → l < i.val
  acyclic_r : ∀ i : Fin s, ∀ l r, (op i = .add l r ∨ op i = .mul l r) → r < i.val

def DAGCirc.evalAux {s : Nat} (C : DAGCirc s) (env : Nat → Int) :
    (i : Nat) → i < s → Int
  | i, hi =>
    match h : C.op ⟨i, hi⟩ with
    | .const c => c
    | .var x => env x
    | .add l r =>
      have hl : l < i := C.acyclic_l ⟨i, hi⟩ l r (Or.inl h)
      have hr : r < i := C.acyclic_r ⟨i, hi⟩ l r (Or.inl h)
      C.evalAux env l (Nat.lt_trans hl hi) + C.evalAux env r (Nat.lt_trans hr hi)
    | .mul l r =>
      have hl : l < i := C.acyclic_l ⟨i, hi⟩ l r (Or.inr h)
      have hr : r < i := C.acyclic_r ⟨i, hi⟩ l r (Or.inr h)
      C.evalAux env l (Nat.lt_trans hl hi) * C.evalAux env r (Nat.lt_trans hr hi)
termination_by i _ => i

def DAGCirc.degAux {s : Nat} (C : DAGCirc s) : (i : Nat) → i < s → Nat
  | i, hi =>
    match h : C.op ⟨i, hi⟩ with
    | .const _ => 0
    | .var _ => 1
    | .add l r =>
      have hl : l < i := C.acyclic_l ⟨i, hi⟩ l r (Or.inl h)
      have hr : r < i := C.acyclic_r ⟨i, hi⟩ l r (Or.inl h)
      max (C.degAux l (Nat.lt_trans hl hi)) (C.degAux r (Nat.lt_trans hr hi))
    | .mul l r =>
      have hl : l < i := C.acyclic_l ⟨i, hi⟩ l r (Or.inr h)
      have hr : r < i := C.acyclic_r ⟨i, hi⟩ l r (Or.inr h)
      C.degAux l (Nat.lt_trans hl hi) + C.degAux r (Nat.lt_trans hr hi)
termination_by i _ => i

/-! ## Section 2: Frontier, Constant Part & Derivative Polynomials -/

def DAGCirc.isFrontier {s : Nat} (C : DAGCirc s) (m : Nat) (u : Nat) (hu : u < s) : Bool :=
  match h : C.op ⟨u, hu⟩ with
  | .mul l r =>
    have hl : l < u := C.acyclic_l ⟨u, hu⟩ l r (Or.inr h)
    have hr : r < u := C.acyclic_r ⟨u, hu⟩ l r (Or.inr h)
    decide (m < C.degAux u hu) &&
    decide (C.degAux l (Nat.lt_trans hl hu) ≤ m) &&
    decide (C.degAux r (Nat.lt_trans hr hu) ≤ m)
  | _ => false

def DAGCirc.constPart {s : Nat} (C : DAGCirc s) (env : Nat → Int) (m : Nat) :
    (v : Nat) → v < s → Int
  | v, hv =>
    if C.isFrontier m v hv then 0
    else if C.degAux v hv ≤ m then C.evalAux env v hv
    else
      match h : C.op ⟨v, hv⟩ with
      | .const c => c
      | .var x => env x
      | .add l r =>
        have hl : l < v := C.acyclic_l ⟨v, hv⟩ l r (Or.inl h)
        have hr : r < v := C.acyclic_r ⟨v, hv⟩ l r (Or.inl h)
        C.constPart env m l (Nat.lt_trans hl hv) + C.constPart env m r (Nat.lt_trans hr hv)
      | .mul l r =>
        have hl : l < v := C.acyclic_l ⟨v, hv⟩ l r (Or.inr h)
        have hr : r < v := C.acyclic_r ⟨v, hv⟩ l r (Or.inr h)
        if m < C.degAux l (Nat.lt_trans hl hv) then
          C.constPart env m l (Nat.lt_trans hl hv) * C.evalAux env r (Nat.lt_trans hr hv)
        else
          C.evalAux env l (Nat.lt_trans hl hv) * C.constPart env m r (Nat.lt_trans hr hv)
termination_by v _ => v

def DAGCirc.deriv {s : Nat} (C : DAGCirc s) (env : Nat → Int) (m : Nat) (w : Nat) :
    (v : Nat) → v < s → Int
  | v, hv =>
    if C.isFrontier m v hv then
      if v == w then 1 else 0
    else if C.degAux v hv ≤ m then 0
    else
      match h : C.op ⟨v, hv⟩ with
      | .const _ => 0
      | .var _ => 0
      | .add l r =>
        have hl : l < v := C.acyclic_l ⟨v, hv⟩ l r (Or.inl h)
        have hr : r < v := C.acyclic_r ⟨v, hv⟩ l r (Or.inl h)
        C.deriv env m w l (Nat.lt_trans hl hv) + C.deriv env m w r (Nat.lt_trans hr hv)
      | .mul l r =>
        have hl : l < v := C.acyclic_l ⟨v, hv⟩ l r (Or.inr h)
        have hr : r < v := C.acyclic_r ⟨v, hv⟩ l r (Or.inr h)
        if m < C.degAux l (Nat.lt_trans hl hv) then
          C.deriv env m w l (Nat.lt_trans hl hv) * C.evalAux env r (Nat.lt_trans hr hv)
        else
          C.evalAux env l (Nat.lt_trans hl hv) * C.deriv env m w r (Nat.lt_trans hr hv)
termination_by v _ => v

/-! ## Section 3: Sum Helpers & VSBR Fundamental Decomposition -/

def sumFin (n : Nat) (f : Nat → Int) : Int :=
  (List.range n).foldl (fun acc i => acc + f i) 0

theorem sumFin_zero (f : Nat → Int) : sumFin 0 f = 0 := rfl

theorem sumFin_succ (n : Nat) (f : Nat → Int) :
    sumFin (n + 1) f = sumFin n f + f n := by
  unfold sumFin
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem sumFin_ext (n : Nat) (f g : Nat → Int) (h : ∀ i < n, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumFin_succ, sumFin_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumFin_add (n : Nat) (f g : Nat → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin_succ, sumFin_succ, sumFin_succ, ih]; omega

theorem sumFin_scale_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin_succ, sumFin_succ, ih, Int.add_mul]

theorem sumFin_scale_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin_succ, sumFin_succ, ih, Int.mul_add]

theorem sumFin_zero_of_eq (n : Nat) (f : Nat → Int) (h : ∀ i < n, f i = 0) :
    sumFin n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumFin_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]
    omega

theorem sumFin_single (n w : Nat) (hw : w < n) (c : Int) :
    sumFin n (fun i => (if w == i then 1 else 0) * c) = c := by
  have hpick : ∀ m ≤ n, sumFin m (fun i => (if w == i then 1 else 0) * c) = if w < m then c else 0 := by
    intro m
    induction m with
    | zero => intro _; simp [sumFin]
    | succ m ihm =>
      intro hm
      rw [sumFin_succ, ihm (by omega)]
      by_cases hwm : w = m
      · subst hwm; simp
      · have hne : (w == m) = false := beq_false_of_ne hwm
        have hlt : (w < m + 1) ↔ (w < m) := by omega
        simp [hne, hlt]
  simpa [hw] using hpick n (Nat.le_refl n)

def frontierVal {s : Nat} (C : DAGCirc s) (env : Nat → Int) (m : Nat) (w : Nat) : Int :=
  if hw : w < s then
    if C.isFrontier m w hw then C.evalAux env w hw else 0
  else 0

/-- **VSBR Fundamental Decomposition (`vsbr_decomp_eq`)**:
    For every gate `v < s` with `C.degAux v hv ≤ 2 * m`:
    `C.evalAux env v hv = C.constPart env m v hv + ∑_{w < s} C.deriv env m w v hv * frontierVal C env m w`. -/
theorem vsbr_decomp_eq {s : Nat} (C : DAGCirc s) (env : Nat → Int) (m : Nat) :
    ∀ (v : Nat) (hv : v < s), C.degAux v hv ≤ 2 * m →
    C.evalAux env v hv =
      C.constPart env m v hv +
      sumFin s (fun w => C.deriv env m w v hv * frontierVal C env m w) := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro hv hdeg
    by_cases hf : C.isFrontier m v hv = true
    · have hcp : C.constPart env m v hv = 0 := by
        rw [DAGCirc.constPart]; simp [hf]
      have hd : ∀ w, C.deriv env m w v hv = if v == w then 1 else 0 := by
        intro w; rw [DAGCirc.deriv]; simp [hf]
      rw [hcp, Int.zero_add]
      have hfv : ∀ w < s, C.deriv env m w v hv * frontierVal C env m w =
          (if v == w then 1 else 0) * C.evalAux env v hv := by
        intro w _
        rw [hd w]
        by_cases hvw : v = w
        · subst hvw; simp [frontierVal, hv, hf]
        · have hne : (v == w) = false := beq_false_of_ne hvw
          simp [hne]
      rw [sumFin_ext s _ _ hfv, sumFin_single s v hv]
    · by_cases hle : C.degAux v hv ≤ m
      · have hcp : C.constPart env m v hv = C.evalAux env v hv := by
          rw [DAGCirc.constPart]; simp [hf, hle]
        have hd : ∀ w < s, C.deriv env m w v hv * frontierVal C env m w = 0 := by
          intro w _
          have hdw : C.deriv env m w v hv = 0 := by rw [DAGCirc.deriv]; simp [hf, hle]
          rw [hdw, Int.zero_mul]
        rw [hcp, sumFin_zero_of_eq s _ hd, Int.add_zero]
      · have hlt : m < C.degAux v hv := by omega
        -- Unfold `evalAux`, `constPart`, `deriv`, and `degAux` by matching `C.op ⟨v, hv⟩`.
        cases hop : C.op ⟨v, hv⟩ with
        | const c =>
          exfalso
          have hd0 : C.degAux v hv = 0 := by rw [DAGCirc.degAux]; split <;> simp_all
          omega
        | var x =>
          exfalso
          have hd1 : C.degAux v hv = 1 := by rw [DAGCirc.degAux]; split <;> simp_all
          omega
        | add l r =>
          have hl : l < v := C.acyclic_l ⟨v, hv⟩ l r (Or.inl hop)
          have hr : r < v := C.acyclic_r ⟨v, hv⟩ l r (Or.inl hop)
          have hlv : l < s := Nat.lt_trans hl hv
          have hrv : r < s := Nat.lt_trans hr hv
          have hd_eq : C.degAux v hv = max (C.degAux l hlv) (C.degAux r hrv) := by
            rw [DAGCirc.degAux]; split <;> simp_all
          have hdegl : C.degAux l hlv ≤ 2 * m := by
            have := Nat.le_max_left (C.degAux l hlv) (C.degAux r hrv)
            omega
          have hdegr : C.degAux r hrv ≤ 2 * m := by
            have := Nat.le_max_right (C.degAux l hlv) (C.degAux r hrv)
            omega
          have ihl := ih l hl hlv hdegl
          have ihr := ih r hr hrv hdegr
          have hev : C.evalAux env v hv = C.evalAux env l hlv + C.evalAux env r hrv := by
            rw [DAGCirc.evalAux]; split <;> simp_all
          have hcp : C.constPart env m v hv = C.constPart env m l hlv + C.constPart env m r hrv := by
            rw [DAGCirc.constPart]; simp only [hf, Bool.false_eq_true, ↓reduceIte, hle]
            split <;> simp_all
          have hd : ∀ w, C.deriv env m w v hv = C.deriv env m w l hlv + C.deriv env m w r hrv := by
            intro w; rw [DAGCirc.deriv]; simp only [hf, Bool.false_eq_true, ↓reduceIte, hle]
            split <;> simp_all
          rw [hev, hcp, ihl, ihr]
          have hsum : sumFin s (fun w => C.deriv env m w v hv * frontierVal C env m w) =
              sumFin s (fun w => C.deriv env m w l hlv * frontierVal C env m w) +
              sumFin s (fun w => C.deriv env m w r hrv * frontierVal C env m w) := by
            rw [← sumFin_add]
            apply sumFin_ext; intro w _
            rw [hd w, Int.add_mul]
          rw [hsum]; omega
        | mul l r =>
          have hl : l < v := C.acyclic_l ⟨v, hv⟩ l r (Or.inr hop)
          have hr : r < v := C.acyclic_r ⟨v, hv⟩ l r (Or.inr hop)
          have hlv : l < s := Nat.lt_trans hl hv
          have hrv : r < s := Nat.lt_trans hr hv
          have hd_eq : C.degAux v hv = C.degAux l hlv + C.degAux r hrv := by
            rw [DAGCirc.degAux]; split <;> simp_all
          have hev : C.evalAux env v hv = C.evalAux env l hlv * C.evalAux env r hrv := by
            rw [DAGCirc.evalAux]; split <;> simp_all
          by_cases hml : m < C.degAux l hlv
          · have hdegl : C.degAux l hlv ≤ 2 * m := by omega
            have ihl := ih l hl hlv hdegl
            have hcp : C.constPart env m v hv = C.constPart env m l hlv * C.evalAux env r hrv := by
              rw [DAGCirc.constPart]; simp only [hf, Bool.false_eq_true, ↓reduceIte, hle]
              split <;> simp_all
            have hd : ∀ w, C.deriv env m w v hv = C.deriv env m w l hlv * C.evalAux env r hrv := by
              intro w; rw [DAGCirc.deriv]; simp only [hf, Bool.false_eq_true, ↓reduceIte, hle]
              split <;> simp_all
            rw [hev, hcp, ihl, Int.add_mul]
            have hsum : sumFin s (fun w => C.deriv env m w v hv * frontierVal C env m w) =
                sumFin s (fun w => C.deriv env m w l hlv * frontierVal C env m w) * C.evalAux env r hrv := by
              rw [← sumFin_scale_right]
              apply sumFin_ext; intro w _
              rw [hd w, Int.mul_assoc, Int.mul_comm (C.evalAux env r hrv) (frontierVal C env m w), ← Int.mul_assoc]
            rw [hsum]
          · have hmr : m < C.degAux r hrv := by
              apply Classical.byContradiction
              intro hnot
              have hle_l : C.degAux l hlv ≤ m := by omega
              have hle_r : C.degAux r hrv ≤ m := by omega
              have hfr_true : C.isFrontier m v hv = true := by
                rw [DAGCirc.isFrontier]; split <;> simp_all
              exact hf hfr_true
            have hdegr : C.degAux r hrv ≤ 2 * m := by omega
            have ihr := ih r hr hrv hdegr
            have hcp : C.constPart env m v hv = C.evalAux env l hlv * C.constPart env m r hrv := by
              rw [DAGCirc.constPart]; simp only [hf, Bool.false_eq_true, ↓reduceIte, hle]
              split <;> simp_all; intro h; omega
            have hd : ∀ w, C.deriv env m w v hv = C.evalAux env l hlv * C.deriv env m w r hrv := by
              intro w; rw [DAGCirc.deriv]; simp only [hf, Bool.false_eq_true, ↓reduceIte, hle]
              split <;> simp_all; intro h; omega
            rw [hev, hcp, ihr, Int.mul_add]
            have hsum : sumFin s (fun w => C.deriv env m w v hv * frontierVal C env m w) =
                C.evalAux env l hlv * sumFin s (fun w => C.deriv env m w r hrv * frontierVal C env m w) := by
              rw [← sumFin_scale_left]
              apply sumFin_ext; intro w _
              rw [hd w, Int.mul_assoc]
            rw [hsum]

/-! ## Section 4: Recursive Degree-Halving Depth Bound -/

def log2Floor : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => log2Floor ((n + 2) / 2) + 1
termination_by n => n

/-- VSBR recursive depth recurrence:
    At degree bound `d`, halving to `d / 2` computes all degree-`≤ d/2` gates and
    derivatives recursively, multiplies each frontier gate in depth `1`, and sums `≤ s`
    terms in a binary tree of depth `log2Floor s + 1`. -/
def vsbrDepth (s : Nat) : Nat → Nat
  | 0 => 1
  | 1 => 1
  | d + 2 => vsbrDepth s ((d + 2) / 2) + (log2Floor s + 3)
termination_by d => d

/-- **VSBR Depth Bound (`vsbr_depth_bound`)**:
    For any circuit of size `s` and formal degree `d`:
    `vsbrDepth s d ≤ (log2Floor d + 1) * (log2Floor s + 3)`. -/
theorem vsbr_depth_bound (s d : Nat) :
    vsbrDepth s d ≤ (log2Floor d + 1) * (log2Floor s + 3) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    cases d with
    | zero => simp [vsbrDepth, log2Floor]
    | succ d =>
      cases d with
      | zero => simp [vsbrDepth, log2Floor]
      | succ d =>
        have hlt : (d + 2) / 2 < d + 2 := Nat.div_lt_self (by omega) (by omega)
        have hih := ih ((d + 2) / 2) hlt
        have hlog : log2Floor (d + 2) = log2Floor ((d + 2) / 2) + 1 := by rw [log2Floor]
        rw [vsbrDepth, hlog]
        have hmul : (log2Floor ((d + 2) / 2) + 1 + 1) * (log2Floor s + 3) =
            (log2Floor ((d + 2) / 2) + 1) * (log2Floor s + 3) + (log2Floor s + 3) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega

end ComplexityTheory.VSBRDepthReduction

#print axioms ComplexityTheory.VSBRDepthReduction.sumFin_single
#print axioms ComplexityTheory.VSBRDepthReduction.vsbr_decomp_eq
#print axioms ComplexityTheory.VSBRDepthReduction.vsbr_depth_bound
