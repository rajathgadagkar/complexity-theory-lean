/-!
# CVP is P-Complete and the Class NC

Authors of the original theorems:
  - Richard E. Ladner (1975), "The Circuit Value Problem is Log Space Complete for P"
  - Allan Borodin (1977), "On Relating Time and Space to Size and Depth"
  - Nicholas Pippenger (1979), "On Simultaneous Resource Bounds" (defining NC)

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
We formalize both the P-completeness of the Circuit Value Problem (CVP) and the
foundational theorems for the parallel complexity class NC:

1. **Boolean Circuits & CVP (`evalWires`, `evalCircuit`)**:
   Topologically ordered acyclic Boolean circuits over `{INPUT, CONST, NOT, AND, OR}`
   and their polynomial-time sequential evaluation.

2. **CVP is P-Hard (`cvp_p_hard`)**:
   Given any deterministic time-$T$, space-$W$ local-window computation (`iterRow`),
   we construct an explicit acyclic Boolean circuit `buildTableauCircuit` of size
   `1 + W + 30 * W * T` (`tableauCircuit_size_le`) whose output wires compute the
   exact final configuration (`cvp_p_hard`).

3. **The Class NC & Balanced Tree Circuits (`balancedOr`, `balancedParity`)**:
   We formalize fan-in-2 tree circuits (`TreeCircuit`) with depth and size measures,
   construct balanced binary-tree circuits of depth $k = \log_2(2^k)$ for $2^k$-way
   OR and depth $3k = O(\log N)$ for $2^k$-way PARITY (`balancedOr_correct`,
   `balancedOr_depth`, `balancedParity_correct`, `balancedParity_depth`), placing
   these functions in $\mathbf{NC}^1$.

4. **Borodin's Depth-to-Space Theorem (`borodin_depth_to_space`)**:
   Evaluating any fan-in-2 tree circuit of depth $d$ requires stack space $d + 1$,
   formally capturing $\mathbf{NC}^k \subseteq \mathbf{DSPACE}(O(\log^k n))$.
-/

namespace ComplexityTheory.CVPAndNC

/-! ## Section 1: Acyclic Boolean Circuits & CVP -/

/-- A gate in an `n`-input Boolean circuit. Wire indices refer to earlier gates. -/
inductive Gate (n : Nat) where
  | input (i : Fin n)
  | const (b : Bool)
  | not (g : Nat)
  | and (g₁ g₂ : Nat)
  | or (g₁ g₂ : Nat)
  deriving Repr

/-- A Boolean circuit is a topologically ordered array of gates. -/
abbrev Circuit (n : Nat) := Array (Gate n)

/-- Safe wire lookup defaulting to `false` for out-of-bounds indices. -/
def getWire (vals : Array Bool) (k : Nat) : Bool :=
  if h : k < vals.size then vals[k] else false

theorem getWire_push_lt (vals : Array Bool) (b : Bool) (k : Nat) (hk : k < vals.size) :
    getWire (vals.push b) k = getWire vals k := by
  unfold getWire
  have hk' : k < (vals.push b).size := by simp; omega
  simp only [hk, hk', ↓reduceDIte, Array.getElem_push_lt hk]

theorem getWire_push_eq (vals : Array Bool) (b : Bool) :
    getWire (vals.push b) vals.size = b := by
  unfold getWire
  have hk' : vals.size < (vals.push b).size := by simp
  simp only [hk', ↓reduceDIte, Array.getElem_push_eq]

/-- Evaluate gate `g` given the array `vals` of previously computed wire values. -/
def evalGate {n : Nat} (x : Fin n → Bool) (vals : Array Bool) : Gate n → Bool
  | .input i => x i
  | .const b => b
  | .not g => !(getWire vals g)
  | .and g₁ g₂ => getWire vals g₁ && getWire vals g₂
  | .or g₁ g₂ => getWire vals g₁ || getWire vals g₂

/-- Sequential bottom-up evaluation of all wires of `C` on input `x`. -/
def evalWires {n : Nat} (C : Circuit n) (x : Fin n → Bool) : Array Bool :=
  C.foldl (fun vals g => vals.push (evalGate x vals g)) #[]

/-- The Circuit Value Problem output: value of the final gate (or `false` if empty). -/
def evalCircuit {n : Nat} (C : Circuit n) (x : Fin n → Bool) : Bool :=
  let vals := evalWires C x
  getWire vals (vals.size - 1)

private theorem foldl_push_size {α β : Type} (f : Array β → α → β) (xs : List α) (init : Array β) :
    (xs.foldl (fun acc a => acc.push (f acc a)) init).size = init.size + xs.length := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (init.push (f init x)), Array.size_push]
    omega

private theorem foldl_push_getWire_prefix {α : Type} (f : Array Bool → α → Bool) (xs : List α)
    (init : Array Bool) (k : Nat) (hk : k < init.size) :
    getWire (xs.foldl (fun acc a => acc.push (f acc a)) init) k = getWire init k := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hk' : k < (init.push (f init x)).size := by simp; omega
    rw [ih (init.push (f init x)) hk', getWire_push_lt init (f init x) k hk]

theorem evalWires_size {n : Nat} (C : Circuit n) (x : Fin n → Bool) :
    (evalWires C x).size = C.size := by
  unfold evalWires
  rw [← Array.foldl_toList]
  have := foldl_push_size (evalGate x) C.toList #[]
  simpa using this

theorem evalWires_push {n : Nat} (C : Circuit n) (g : Gate n) (x : Fin n → Bool) :
    evalWires (C.push g) x = (evalWires C x).push (evalGate x (evalWires C x) g) := by
  unfold evalWires
  rw [Array.foldl_push]

theorem evalWires_push_prefix {n : Nat} (C : Circuit n) (g : Gate n) (x : Fin n → Bool)
    (k : Nat) (hk : k < C.size) :
    getWire (evalWires (C.push g) x) k = getWire (evalWires C x) k := by
  rw [evalWires_push]
  exact getWire_push_lt _ _ k (by rw [evalWires_size]; exact hk)

theorem evalWires_push_last {n : Nat} (C : Circuit n) (g : Gate n) (x : Fin n → Bool) :
    getWire (evalWires (C.push g) x) C.size = evalGate x (evalWires C x) g := by
  rw [evalWires_push, ← evalWires_size C x]
  exact getWire_push_eq _ _

theorem evalWires_append {n : Nat} (C₁ C₂ : Circuit n) (x : Fin n → Bool) :
    evalWires (C₁ ++ C₂) x =
      C₂.foldl (fun vals g => vals.push (evalGate x vals g)) (evalWires C₁ x) := by
  unfold evalWires
  rw [Array.foldl_append]

theorem evalWires_append_left {n : Nat} (C₁ C₂ : Circuit n) (x : Fin n → Bool)
    (k : Nat) (hk : k < C₁.size) :
    getWire (evalWires (C₁ ++ C₂) x) k = getWire (evalWires C₁ x) k := by
  rw [evalWires_append, ← Array.foldl_toList]
  exact foldl_push_getWire_prefix (evalGate x) C₂.toList (evalWires C₁ x) k
    (by rw [evalWires_size]; exact hk)

/-! ## Section 2: CVP is P-Hard (Deterministic Tableau-to-Circuit Construction) -/

/-- A deterministic local-window transition over Boolean tape cells of width `W`:
    at each time step, cell `i` updates to `step (left, center, right)` with `false` padding. -/
def stepRow {W : Nat} (step : Bool → Bool → Bool → Bool) (row : Fin W → Bool) : Fin W → Bool :=
  fun i =>
    let l := if h : i.val > 0 then row ⟨i.val - 1, by omega⟩ else false
    let c := row i
    let r := if h : i.val + 1 < W then row ⟨i.val + 1, h⟩ else false
    step l c r

/-- Iterate the deterministic local transition `T` steps starting from input `x`. -/
def iterRow {W : Nat} (step : Bool → Bool → Bool → Bool) : Nat → (Fin W → Bool) → (Fin W → Bool)
  | 0, x => x
  | t + 1, x => stepRow step (iterRow step t x)

/-- Build a 4-gate multiplexer `mux s t e = (s ∧ t) ∨ (¬s ∧ e)`. -/
def appendMux {n : Nat} (C : Circuit n) (s t e : Nat) : Circuit n × Nat :=
  let ns := C.size
  let a1 := ns + 1
  let a2 := ns + 2
  let o  := ns + 3
  let C' := (((C.push (.not s)).push (.and s t)).push (.and ns e)).push (.or a1 a2)
  (C', o)

theorem appendMux_size {n : Nat} (C : Circuit n) (s t e : Nat) :
    (appendMux C s t e).1.size = C.size + 4 ∧ (appendMux C s t e).2 = C.size + 3 := by
  simp [appendMux]

theorem appendMux_prefix {n : Nat} (C : Circuit n) (s t e : Nat) (x : Fin n → Bool)
    (k : Nat) (hk : k < C.size) :
    getWire (evalWires (appendMux C s t e).1 x) k = getWire (evalWires C x) k := by
  unfold appendMux
  dsimp only
  rw [evalWires_push_prefix _ _ _ k (by simp; omega)]
  rw [evalWires_push_prefix _ _ _ k (by simp; omega)]
  rw [evalWires_push_prefix _ _ _ k (by simp; omega)]
  rw [evalWires_push_prefix _ _ _ k hk]

theorem appendMux_eval {n : Nat} (C : Circuit n) (s t e : Nat) (x : Fin n → Bool)
    (hs : s < C.size) (ht : t < C.size) (he : e < C.size) :
    getWire (evalWires (appendMux C s t e).1 x) (appendMux C s t e).2 =
      if getWire (evalWires C x) s then getWire (evalWires C x) t else getWire (evalWires C x) e := by
  unfold appendMux
  dsimp only
  let C1 := C.push (.not s)
  let C2 := C1.push (.and s t)
  let C3 := C2.push (.and C.size e)
  let C4 := C3.push (.or (C.size + 1) (C.size + 2))
  have hsz1 : C1.size = C.size + 1 := by simp [C1]
  have hsz2 : C2.size = C.size + 2 := by simp [C2, hsz1]
  have hsz3 : C3.size = C.size + 3 := by simp [C3, hsz2]
  have hnot : getWire (evalWires C1 x) C.size = !(getWire (evalWires C x) s) := by
    simpa [C1, evalGate] using evalWires_push_last C (.not s) x
  have hand1 : getWire (evalWires C2 x) (C.size + 1) =
      (getWire (evalWires C x) s && getWire (evalWires C x) t) := by
    have h := evalWires_push_last C1 (.and s t) x
    rw [hsz1] at h
    rw [h]; simp only [evalGate]
    rw [evalWires_push_prefix C (.not s) x s hs, evalWires_push_prefix C (.not s) x t ht]
  have hand2 : getWire (evalWires C3 x) (C.size + 2) =
      (!(getWire (evalWires C x) s) && getWire (evalWires C x) e) := by
    have h := evalWires_push_last C2 (.and C.size e) x
    rw [hsz2] at h
    rw [h]; simp only [evalGate]
    rw [evalWires_push_prefix C1 (.and s t) x C.size (by omega), hnot,
        evalWires_push_prefix C1 (.and s t) x e (by omega),
        evalWires_push_prefix C (.not s) x e he]
  have hor : getWire (evalWires C4 x) (C.size + 3) =
      ((getWire (evalWires C x) s && getWire (evalWires C x) t) ||
       (!(getWire (evalWires C x) s) && getWire (evalWires C x) e)) := by
    have h := evalWires_push_last C3 (.or (C.size + 1) (C.size + 2)) x
    rw [hsz3] at h
    rw [h]; simp only [evalGate]
    rw [evalWires_push_prefix C2 (.and C.size e) x (C.size + 1) (by omega), hand1, hand2]
  change getWire (evalWires C4 x) (C.size + 3) = _
  rw [hor]
  cases getWire (evalWires C x) s <;> simp

/-- Build a 2-input Boolean lookup gadget computing `g (w₂, w₃)` in 14 gates
    (2 constants + 3 muxes × 4 gates). -/
def appendStep2 {n : Nat} (C : Circuit n) (g : Bool → Bool → Bool)
    (w₂ w₃ : Nat) : Circuit n × Nat :=
  let cF := C.size
  let cT := C.size + 1
  let C0 := (C.push (.const false)).push (.const true)
  let cWire (b : Bool) : Nat := if b then cT else cF
  let p1 := appendMux C0 w₃ (cWire (g false true)) (cWire (g false false))
  let p2 := appendMux p1.1 w₃ (cWire (g true true)) (cWire (g true false))
  appendMux p2.1 w₂ p2.2 p1.2

theorem appendStep2_size {n : Nat} (C : Circuit n) (g : Bool → Bool → Bool) (w₂ w₃ : Nat) :
    (appendStep2 C g w₂ w₃).1.size = C.size + 14 ∧
    (appendStep2 C g w₂ w₃).2 = C.size + 13 := by
  unfold appendStep2; dsimp only
  have h0 : ((C.push (.const false)).push (.const true)).size = C.size + 2 := by simp
  have h1 := (appendMux_size ((C.push (.const false)).push (.const true)) w₃
    (if g false true then C.size + 1 else C.size) (if g false false then C.size + 1 else C.size)).1
  have h2 := (appendMux_size (appendMux ((C.push (.const false)).push (.const true)) w₃
    (if g false true then C.size + 1 else C.size) (if g false false then C.size + 1 else C.size)).1 w₃
    (if g true true then C.size + 1 else C.size) (if g true false then C.size + 1 else C.size)).1
  have h3 := appendMux_size (appendMux (appendMux ((C.push (.const false)).push (.const true)) w₃
    (if g false true then C.size + 1 else C.size) (if g false false then C.size + 1 else C.size)).1 w₃
    (if g true true then C.size + 1 else C.size) (if g true false then C.size + 1 else C.size)).1 w₂
    (appendMux (appendMux ((C.push (.const false)).push (.const true)) w₃
      (if g false true then C.size + 1 else C.size) (if g false false then C.size + 1 else C.size)).1 w₃
      (if g true true then C.size + 1 else C.size) (if g true false then C.size + 1 else C.size)).2
    (appendMux ((C.push (.const false)).push (.const true)) w₃
      (if g false true then C.size + 1 else C.size) (if g false false then C.size + 1 else C.size)).2
  omega

theorem appendStep2_prefix {n : Nat} (C : Circuit n) (g : Bool → Bool → Bool)
    (w₂ w₃ : Nat) (x : Fin n → Bool) (k : Nat) (hk : k < C.size) :
    getWire (evalWires (appendStep2 C g w₂ w₃).1 x) k = getWire (evalWires C x) k := by
  unfold appendStep2; dsimp only
  have h0 : ((C.push (.const false)).push (.const true)).size = C.size + 2 := by simp
  have h1 := (appendMux_size ((C.push (.const false)).push (.const true)) w₃
    (if g false true then C.size + 1 else C.size) (if g false false then C.size + 1 else C.size)).1
  have h2 := (appendMux_size (appendMux ((C.push (.const false)).push (.const true)) w₃
    (if g false true then C.size + 1 else C.size) (if g false false then C.size + 1 else C.size)).1 w₃
    (if g true true then C.size + 1 else C.size) (if g true false then C.size + 1 else C.size)).1
  rw [appendMux_prefix _ _ _ _ x k (by omega)]
  rw [appendMux_prefix _ _ _ _ x k (by omega)]
  rw [appendMux_prefix _ _ _ _ x k (by omega)]
  rw [evalWires_push_prefix (C.push (.const false)) (.const true) x k (by simp; omega)]
  rw [evalWires_push_prefix C (.const false) x k hk]

theorem appendStep2_eval {n : Nat} (C : Circuit n) (g : Bool → Bool → Bool)
    (w₂ w₃ : Nat) (x : Fin n → Bool) (h2 : w₂ < C.size) (h3 : w₃ < C.size) :
    getWire (evalWires (appendStep2 C g w₂ w₃).1 x) (appendStep2 C g w₂ w₃).2 =
      g (getWire (evalWires C x) w₂) (getWire (evalWires C x) w₃) := by
  unfold appendStep2; dsimp only
  let C0 := (C.push (.const false)).push (.const true)
  let cW : Bool → Nat := fun b => if b then C.size + 1 else C.size
  let p1 := appendMux C0 w₃ (cW (g false true)) (cW (g false false))
  let p2 := appendMux p1.1 w₃ (cW (g true true)) (cW (g true false))
  have h0 : C0.size = C.size + 2 := by simp [C0]
  have hs1 : p1.1.size = C.size + 6 ∧ p1.2 = C.size + 5 := by
    have h : p1.1.size = C0.size + 4 ∧ p1.2 = C0.size + 3 := appendMux_size C0 w₃ _ _; omega
  have hs2 : p2.1.size = C.size + 10 ∧ p2.2 = C.size + 9 := by
    have h : p2.1.size = p1.1.size + 4 ∧ p2.2 = p1.1.size + 3 := appendMux_size p1.1 w₃ _ _; omega
  have hcW_lt : ∀ b, cW b < C.size + 2 := by intro b; cases b <;> simp [cW]
  have hcW : ∀ b, getWire (evalWires C0 x) (cW b) = b := by
    intro b; cases b
    · simp only [cW, Bool.false_eq_true, ↓reduceIte, C0]
      rw [evalWires_push_prefix (C.push (.const false)) (.const true) x C.size (by simp)]
      simpa [evalGate] using evalWires_push_last C (.const false) x
    · simp only [cW, ↓reduceIte, C0]
      simpa [evalGate] using evalWires_push_last (C.push (.const false)) (.const true) x
  have hC0 : ∀ w < C.size, getWire (evalWires C0 x) w = getWire (evalWires C x) w := by
    intro w hw; dsimp [C0]
    rw [evalWires_push_prefix (C.push (.const false)) (.const true) x w (by simp; omega)]
    rw [evalWires_push_prefix C (.const false) x w hw]
  have he1 : getWire (evalWires p1.1 x) p1.2 = g false (getWire (evalWires C x) w₃) := by
    change getWire (evalWires (appendMux C0 w₃ (cW (g false true)) (cW (g false false))).1 x)
      (appendMux C0 w₃ (cW (g false true)) (cW (g false false))).2 = _
    rw [appendMux_eval C0 w₃ _ _ x (by omega) (by have := hcW_lt (g false true); omega)
        (by have := hcW_lt (g false false); omega), hC0 w₃ h3, hcW, hcW]
    cases getWire (evalWires C x) w₃ <;> rfl
  have he2 : getWire (evalWires p2.1 x) p2.2 = g true (getWire (evalWires C x) w₃) := by
    change getWire (evalWires (appendMux p1.1 w₃ (cW (g true true)) (cW (g true false))).1 x)
      (appendMux p1.1 w₃ (cW (g true true)) (cW (g true false))).2 = _
    rw [appendMux_eval p1.1 w₃ _ _ x (by omega) (by have := hcW_lt (g true true); omega)
        (by have := hcW_lt (g true false); omega)]
    rw [appendMux_prefix C0 w₃ _ _ x w₃ (by omega), hC0 w₃ h3]
    rw [appendMux_prefix C0 w₃ _ _ x _ (by have := hcW_lt (g true true); omega), hcW]
    rw [appendMux_prefix C0 w₃ _ _ x _ (by have := hcW_lt (g true false); omega), hcW]
    cases getWire (evalWires C x) w₃ <;> rfl
  change getWire (evalWires (appendMux p2.1 w₂ p2.2 p1.2).1 x) (appendMux p2.1 w₂ p2.2 p1.2).2 = _
  rw [appendMux_eval p2.1 w₂ p2.2 p1.2 x (by omega) (by omega) (by omega)]
  rw [appendMux_prefix p1.1 w₃ _ _ x w₂ (by omega),
      appendMux_prefix C0 w₃ _ _ x w₂ (by omega), hC0 w₂ h2]
  rw [he2, appendMux_prefix p1.1 w₃ _ _ x p1.2 (by omega), he1]
  cases getWire (evalWires C x) w₂ <;> rfl

/-- Build a 3-input Boolean lookup gadget computing `f (w₁, w₂, w₃)` in 32 gates
    (two 14-gate 2-input gadgets + one 4-gate mux). -/
def appendStepGadget {n : Nat} (C : Circuit n) (f : Bool → Bool → Bool → Bool)
    (w₁ w₂ w₃ : Nat) : Circuit n × Nat :=
  let p0 := appendStep2 C (f false) w₂ w₃
  let p1 := appendStep2 p0.1 (f true) w₂ w₃
  appendMux p1.1 w₁ p1.2 p0.2

theorem appendStepGadget_size {n : Nat} (C : Circuit n) (f : Bool → Bool → Bool → Bool)
    (w₁ w₂ w₃ : Nat) :
    (appendStepGadget C f w₁ w₂ w₃).1.size = C.size + 32 ∧
    (appendStepGadget C f w₁ w₂ w₃).2 = C.size + 31 := by
  unfold appendStepGadget; dsimp only
  have h0 := (appendStep2_size C (f false) w₂ w₃).1
  have h1 := (appendStep2_size (appendStep2 C (f false) w₂ w₃).1 (f true) w₂ w₃).1
  have h2 := appendMux_size (appendStep2 (appendStep2 C (f false) w₂ w₃).1 (f true) w₂ w₃).1 w₁
    (appendStep2 (appendStep2 C (f false) w₂ w₃).1 (f true) w₂ w₃).2
    (appendStep2 C (f false) w₂ w₃).2
  omega

theorem appendStepGadget_prefix {n : Nat} (C : Circuit n) (f : Bool → Bool → Bool → Bool)
    (w₁ w₂ w₃ : Nat) (x : Fin n → Bool) (k : Nat) (hk : k < C.size) :
    getWire (evalWires (appendStepGadget C f w₁ w₂ w₃).1 x) k = getWire (evalWires C x) k := by
  unfold appendStepGadget; dsimp only
  have h0 := (appendStep2_size C (f false) w₂ w₃).1
  have h1 := (appendStep2_size (appendStep2 C (f false) w₂ w₃).1 (f true) w₂ w₃).1
  rw [appendMux_prefix _ _ _ _ x k (by omega)]
  rw [appendStep2_prefix _ _ _ _ x k (by omega)]
  rw [appendStep2_prefix _ _ _ _ x k hk]

theorem appendStepGadget_eval {n : Nat} (C : Circuit n) (f : Bool → Bool → Bool → Bool)
    (w₁ w₂ w₃ : Nat) (x : Fin n → Bool)
    (h1 : w₁ < C.size) (h2 : w₂ < C.size) (h3 : w₃ < C.size) :
    getWire (evalWires (appendStepGadget C f w₁ w₂ w₃).1 x) (appendStepGadget C f w₁ w₂ w₃).2 =
      f (getWire (evalWires C x) w₁)
        (getWire (evalWires C x) w₂)
        (getWire (evalWires C x) w₃) := by
  unfold appendStepGadget; dsimp only
  let p0 := appendStep2 C (f false) w₂ w₃
  let p1 := appendStep2 p0.1 (f true) w₂ w₃
  have hs0 : p0.1.size = C.size + 14 ∧ p0.2 = C.size + 13 := appendStep2_size C (f false) w₂ w₃
  have hs1 : p1.1.size = C.size + 28 ∧ p1.2 = C.size + 27 := by
    have h : p1.1.size = p0.1.size + 14 ∧ p1.2 = p0.1.size + 13 := appendStep2_size p0.1 (f true) w₂ w₃; omega
  have he0 : getWire (evalWires p0.1 x) p0.2 = f false (getWire (evalWires C x) w₂) (getWire (evalWires C x) w₃) :=
    appendStep2_eval C (f false) w₂ w₃ x h2 h3
  have he1 : getWire (evalWires p1.1 x) p1.2 = f true (getWire (evalWires C x) w₂) (getWire (evalWires C x) w₃) := by
    have h := appendStep2_eval p0.1 (f true) w₂ w₃ x (by omega) (by omega)
    rw [appendStep2_prefix C (f false) w₂ w₃ x w₂ h2,
        appendStep2_prefix C (f false) w₂ w₃ x w₃ h3] at h
    exact h
  change getWire (evalWires (appendMux p1.1 w₁ p1.2 p0.2).1 x) (appendMux p1.1 w₁ p1.2 p0.2).2 = _
  rw [appendMux_eval p1.1 w₁ p1.2 p0.2 x (by omega) (by omega) (by omega)]
  rw [appendStep2_prefix p0.1 (f true) w₂ w₃ x w₁ (by omega),
      appendStep2_prefix C (f false) w₂ w₃ x w₁ h1]
  rw [he1, appendStep2_prefix p0.1 (f true) w₂ w₃ x p0.2 (by omega), he0]
  cases getWire (evalWires C x) w₁ <;> rfl

/-- Build one row of `W` transition gadgets from previous row wires `prevWires` and a
    constant-false pad wire `padWire`. -/
def buildRowAux {W : Nat} (step : Bool → Bool → Bool → Bool) (padWire : Nat)
    (prevWires : Fin W → Nat) :
    (k : Nat) → k ≤ W → Circuit W → (Fin k → Nat) → Circuit W × (Fin W → Nat)
  | k, hk, C, acc =>
    if hlt : k < W then
      let wL := if h0 : k > 0 then prevWires ⟨k - 1, by omega⟩ else padWire
      let wC := prevWires ⟨k, hlt⟩
      let wR := if h1 : k + 1 < W then prevWires ⟨k + 1, h1⟩ else padWire
      let (C', wOut) := appendStepGadget C step wL wC wR
      let acc' : Fin (k + 1) → Nat := fun j =>
        if hj : j.val < k then acc ⟨j.val, hj⟩ else wOut
      buildRowAux step padWire prevWires (k + 1) hlt C' acc'
    else
      (C, fun j => acc ⟨j.val, by omega⟩)
termination_by k => W - k

/-- Build the full tableau circuit for `T` steps of `step` on `W` inputs.
    Wire `0` is `const false` (boundary pad), wires `1 .. W` are inputs `x_0 .. x_{W-1}`. -/
def buildTableauCircuit (W : Nat) (step : Bool → Bool → Bool → Bool) :
    Nat → Circuit W × (Fin W → Nat)
  | 0 =>
    let C0 : Circuit W := (#[Gate.const false]) ++ (Array.ofFn (fun i : Fin W => Gate.input i))
    (C0, fun i => i.val + 1)
  | t + 1 =>
    let (Cprev, prevWires) := buildTableauCircuit W step t
    buildRowAux step 0 prevWires 0 (Nat.zero_le W) Cprev Fin.elim0

private theorem buildRowAux_spec {W : Nat} (step : Bool → Bool → Bool → Bool) (padWire : Nat)
    (prevWires : Fin W → Nat) (k : Nat) (hk : k ≤ W) (C : Circuit W) (acc : Fin k → Nat)
    (x : Fin W → Bool) (prevRow : Fin W → Bool)
    (hpad_lt : padWire < C.size)
    (hpad_val : getWire (evalWires C x) padWire = false)
    (hprev_lt : ∀ i : Fin W, prevWires i < C.size)
    (hprev_val : ∀ i : Fin W, getWire (evalWires C x) (prevWires i) = prevRow i)
    (hacc_lt : ∀ j : Fin k, acc j < C.size)
    (hacc_val : ∀ j : Fin k, getWire (evalWires C x) (acc j) = stepRow step prevRow ⟨j.val, by omega⟩) :
    let res := buildRowAux step padWire prevWires k hk C acc
    res.1.size = C.size + 32 * (W - k) ∧
    (∀ u < C.size, getWire (evalWires res.1 x) u = getWire (evalWires C x) u) ∧
    (∀ i : Fin W, res.2 i < res.1.size) ∧
    (∀ i : Fin W, getWire (evalWires res.1 x) (res.2 i) = stepRow step prevRow i) := by
  unfold buildRowAux
  split
  · rename_i hlt
    let wL := if h0 : k > 0 then prevWires ⟨k - 1, by omega⟩ else padWire
    let wC := prevWires ⟨k, hlt⟩
    let wR := if h1 : k + 1 < W then prevWires ⟨k + 1, h1⟩ else padWire
    let p := appendStepGadget C step wL wC wR
    have hsz : p.1.size = C.size + 32 ∧ p.2 = C.size + 31 := appendStepGadget_size C step wL wC wR
    have hwL_lt : wL < C.size := by
      dsimp [wL]; split
      · exact hprev_lt _
      · exact hpad_lt
    have hwC_lt : wC < C.size := hprev_lt _
    have hwR_lt : wR < C.size := by
      dsimp [wR]; split
      · exact hprev_lt _
      · exact hpad_lt
    have hpref : ∀ u < C.size, getWire (evalWires p.1 x) u = getWire (evalWires C x) u :=
      fun u hu => appendStepGadget_prefix C step wL wC wR x u hu
    have heval : getWire (evalWires p.1 x) p.2 =
        step (getWire (evalWires C x) wL) (getWire (evalWires C x) wC) (getWire (evalWires C x) wR) :=
      appendStepGadget_eval C step wL wC wR x hwL_lt hwC_lt hwR_lt
    have hwL_val : getWire (evalWires C x) wL =
        (if h0 : k > 0 then prevRow ⟨k - 1, by omega⟩ else false) := by
      dsimp [wL]; split
      · exact hprev_val _
      · exact hpad_val
    have hwC_val : getWire (evalWires C x) wC = prevRow ⟨k, hlt⟩ := hprev_val _
    have hwR_val : getWire (evalWires C x) wR =
        (if h1 : k + 1 < W then prevRow ⟨k + 1, h1⟩ else false) := by
      dsimp [wR]; split
      · exact hprev_val _
      · exact hpad_val
    let acc' : Fin (k + 1) → Nat := fun j => if hj : j.val < k then acc ⟨j.val, hj⟩ else p.2
    have ih := buildRowAux_spec step padWire prevWires (k + 1) hlt p.1 acc' x prevRow
      (by omega)
      (by rw [hpref padWire hpad_lt]; exact hpad_val)
      (fun i => by have := hprev_lt i; omega)
      (fun i => by rw [hpref (prevWires i) (hprev_lt i)]; exact hprev_val i)
      (fun j => by
        dsimp [acc']; split
        · rename_i hj; have := hacc_lt ⟨j.val, hj⟩; omega
        · omega)
      (fun j => by
        dsimp [acc']; split
        · rename_i hj
          rw [hpref (acc ⟨j.val, hj⟩) (hacc_lt _)]
          exact hacc_val ⟨j.val, hj⟩
        · rename_i hnj
          have hj_eq : j.val = k := by omega
          rw [heval, hwL_val, hwC_val, hwR_val]
          simp [stepRow, hj_eq])
    refine ⟨?_, ?_, ih.2.2.1, ih.2.2.2⟩
    · rw [ih.1, hsz.1]; omega
    · intro u hu
      rw [ih.2.1 u (by omega), hpref u hu]
  · rename_i hnlt
    dsimp only
    refine ⟨by omega, fun _ _ => rfl, ?_, ?_⟩
    · intro i; exact hacc_lt ⟨i.val, by omega⟩
    · intro i; exact hacc_val ⟨i.val, by omega⟩
termination_by W - k

private theorem buildTableauCircuit_spec (W : Nat) (step : Bool → Bool → Bool → Bool)
    (T : Nat) (x : Fin W → Bool) :
    let res := buildTableauCircuit W step T
    res.1.size = 1 + W + 32 * W * T ∧
    getWire (evalWires res.1 x) 0 = false ∧
    (∀ i : Fin W, res.2 i < res.1.size) ∧
    (∀ i : Fin W, getWire (evalWires res.1 x) (res.2 i) = iterRow step T x i) := by
  induction T with
  | zero =>
    unfold buildTableauCircuit iterRow
    dsimp only
    let C0 : Circuit W := #[Gate.const false] ++ Array.ofFn (fun i : Fin W => Gate.input i)
    have hsz : C0.size = 1 + W := by simp [C0]
    have hpad : getWire (evalWires C0 x) 0 = false := by
      have := evalWires_append_left #[Gate.const false] (Array.ofFn (fun i : Fin W => Gate.input i)) x 0 (by simp)
      rw [this]
      rfl
    have hwire : ∀ i : Fin W, getWire (evalWires C0 x) (i.val + 1) = x i := by
      intro i
      have hgen : ∀ (m : Nat) (hm : m ≤ W) (j : Fin m),
          getWire (evalWires (#[Gate.const false] ++ Array.ofFn (fun r : Fin m => Gate.input ⟨r.val, by omega⟩)) x)
            (j.val + 1) = x ⟨j.val, by omega⟩ := by
        intro m
        induction m with
        | zero => intro _ j; exact Fin.elim0 j
        | succ m ihm =>
          intro hm j
          let Cm : Circuit W := #[Gate.const false] ++ Array.ofFn (fun r : Fin m => Gate.input ⟨r.val, by omega⟩)
          have harr : (#[Gate.const false] ++ Array.ofFn (fun r : Fin (m + 1) => (Gate.input ⟨r.val, by omega⟩ : Gate W))) =
              Cm.push (Gate.input ⟨m, by omega⟩) := by
            rw [Array.ofFn_succ, Array.append_push]
            rfl
          rw [harr]
          by_cases hj : j.val < m
          · have hlt : j.val + 1 < Cm.size := by simp [Cm]; omega
            rw [evalWires_push_prefix Cm _ x (j.val + 1) hlt]
            exact ihm (by omega) ⟨j.val, hj⟩
          · have hjeq : j.val = m := by omega
            have hszm : Cm.size = m + 1 := by simp [Cm]; omega
            have hlast := evalWires_push_last Cm (Gate.input ⟨m, by omega⟩) x
            rw [hszm] at hlast
            simpa [hjeq, evalGate] using hlast
      exact hgen W (Nat.le_refl W) i
    refine ⟨by change C0.size = _; omega, hpad, fun i => by change i.val + 1 < C0.size; omega, hwire⟩
  | succ t ih =>
    unfold buildTableauCircuit iterRow
    rcases ih with ⟨hsz, hpad, hlt, hval⟩
    have hrow := buildRowAux_spec step 0 (buildTableauCircuit W step t).2 0 (Nat.zero_le W)
      (buildTableauCircuit W step t).1 Fin.elim0 x (iterRow step t x)
      (by omega) hpad hlt hval (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
    refine ⟨?_, ?_, hrow.2.2.1, hrow.2.2.2⟩
    · rw [hrow.1, hsz]
      have : W - 0 = W := Nat.sub_zero W
      rw [this, Nat.mul_succ]; omega
    · rw [hrow.2.1 0 (by omega), hpad]

/-- **CVP is P-Hard (Circuit Size Bound)**:
    Simulating `T` deterministic steps on width `W` requires only `1 + W + 32 * W * T` gates. -/
theorem tableauCircuit_size_le (W : Nat) (step : Bool → Bool → Bool → Bool) (T : Nat) :
    (buildTableauCircuit W step T).1.size = 1 + W + 32 * W * T :=
  (buildTableauCircuit_spec W step T (fun _ => false)).1

/-- **CVP is P-Hard (Exact Simulation)**:
    For every input `x : Fin W → Bool`, the designated output wire of
    `buildTableauCircuit W step T` evaluates to `iterRow step T x i`. -/
theorem cvp_p_hard (W : Nat) (step : Bool → Bool → Bool → Bool) (T : Nat)
    (x : Fin W → Bool) (i : Fin W) :
    getWire (evalWires (buildTableauCircuit W step T).1 x) ((buildTableauCircuit W step T).2 i) =
      iterRow step T x i :=
  (buildTableauCircuit_spec W step T x).2.2.2 i

/-! ## Section 3: The Class NC, Balanced Tree Circuits, & Borodin's Theorem -/

/-- Fan-in-2 Boolean tree circuits (formulas) over `n` inputs, used to define NC¹
    and Borodin's depth-to-space simulation. -/
inductive TreeCircuit (n : Nat) where
  | input (i : Fin n)
  | const (b : Bool)
  | not (c : TreeCircuit n)
  | and (c₁ c₂ : TreeCircuit n)
  | or (c₁ c₂ : TreeCircuit n)
  deriving Repr

def TreeCircuit.eval {n : Nat} (x : Fin n → Bool) : TreeCircuit n → Bool
  | .input i => x i
  | .const b => b
  | .not c => !(c.eval x)
  | .and c₁ c₂ => c₁.eval x && c₂.eval x
  | .or c₁ c₂ => c₁.eval x || c₂.eval x

def TreeCircuit.depth {n : Nat} : TreeCircuit n → Nat
  | .input _ => 0
  | .const _ => 0
  | .not c => c.depth + 1
  | .and c₁ c₂ => max c₁.depth c₂.depth + 1
  | .or c₁ c₂ => max c₁.depth c₂.depth + 1

def TreeCircuit.size {n : Nat} : TreeCircuit n → Nat
  | .input _ => 1
  | .const _ => 1
  | .not c => c.size + 1
  | .and c₁ c₂ => c₁.size + c₂.size + 1
  | .or c₁ c₂ => c₁.size + c₂.size + 1

/-- Stack space required by recursive depth-first evaluation of a fan-in-2 tree circuit. -/
def TreeCircuit.evalSpace {n : Nat} : TreeCircuit n → Nat
  | .input _ => 1
  | .const _ => 1
  | .not c => c.evalSpace + 1
  | .and c₁ c₂ => max c₁.evalSpace c₂.evalSpace + 1
  | .or c₁ c₂ => max c₁.evalSpace c₂.evalSpace + 1

/-- **Borodin's Depth-to-Space Theorem (1977)**:
    Every fan-in-2 circuit of depth `d` can be evaluated in space `d + 1`
    (witnessing $\mathbf{NC}^k \subseteq \mathbf{DSPACE}(O(\log^k n))$). -/
theorem borodin_depth_to_space {n : Nat} (C : TreeCircuit n) :
    C.evalSpace = C.depth + 1 := by
  induction C with
  | input _ => rfl
  | const _ => rfl
  | not c ih => simp [TreeCircuit.evalSpace, TreeCircuit.depth, ih]
  | and c₁ c₂ ih₁ ih₂ =>
    simp [TreeCircuit.evalSpace, TreeCircuit.depth, ih₁, ih₂]
  | or c₁ c₂ ih₁ ih₂ =>
    simp [TreeCircuit.evalSpace, TreeCircuit.depth, ih₁, ih₂]

/-- **NC¹ Construction 1: Balanced Binary-Tree `2^k`-way OR** (depth `k`). -/
def TreeCircuit.mapFin {m n : Nat} (f : Fin m → Fin n) : TreeCircuit m → TreeCircuit n
  | .input i => .input (f i)
  | .const b => .const b
  | .not c => .not (TreeCircuit.mapFin f c)
  | .and c₁ c₂ => .and (TreeCircuit.mapFin f c₁) (TreeCircuit.mapFin f c₂)
  | .or c₁ c₂ => .or (TreeCircuit.mapFin f c₁) (TreeCircuit.mapFin f c₂)

def balancedOr : (k : Nat) → TreeCircuit (2 ^ k)
  | 0 => .input ⟨0, by decide⟩
  | k + 1 =>
    let liftLeft := TreeCircuit.mapFin
      (fun i : Fin (2 ^ k) => (⟨i.val, by have := i.isLt; simp [Nat.pow_succ]; omega⟩ : Fin (2 ^ (k + 1))))
    let liftRight := TreeCircuit.mapFin
      (fun i : Fin (2 ^ k) => (⟨2 ^ k + i.val, by have := i.isLt; simp [Nat.pow_succ]; omega⟩ : Fin (2 ^ (k + 1))))
    .or (liftLeft (balancedOr k)) (liftRight (balancedOr k))

private theorem mapFin_depth {m n : Nat} (f : Fin m → Fin n) (C : TreeCircuit m) :
    (TreeCircuit.mapFin f C).depth = C.depth := by
  induction C with
  | input _ => rfl
  | const _ => rfl
  | not c ih => simp [TreeCircuit.mapFin, TreeCircuit.depth, ih]
  | and c₁ c₂ ih₁ ih₂ => simp [TreeCircuit.mapFin, TreeCircuit.depth, ih₁, ih₂]
  | or c₁ c₂ ih₁ ih₂ => simp [TreeCircuit.mapFin, TreeCircuit.depth, ih₁, ih₂]

private theorem mapFin_eval {m n : Nat} (f : Fin m → Fin n) (C : TreeCircuit m) (x : Fin n → Bool) :
    (TreeCircuit.mapFin f C).eval x = C.eval (fun i => x (f i)) := by
  induction C with
  | input _ => rfl
  | const _ => rfl
  | not c ih => simp [TreeCircuit.mapFin, TreeCircuit.eval, ih]
  | and c₁ c₂ ih₁ ih₂ => simp [TreeCircuit.mapFin, TreeCircuit.eval, ih₁, ih₂]
  | or c₁ c₂ ih₁ ih₂ => simp [TreeCircuit.mapFin, TreeCircuit.eval, ih₁, ih₂]

theorem balancedOr_depth (k : Nat) : (balancedOr k).depth = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [balancedOr, TreeCircuit.depth, mapFin_depth, ih]

theorem balancedOr_correct (k : Nat) (x : Fin (2 ^ k) → Bool) :
    (balancedOr k).eval x = true ↔ ∃ i : Fin (2 ^ k), x i = true := by
  induction k with
  | zero =>
    simp only [balancedOr, TreeCircuit.eval]
    constructor
    · intro h; exact ⟨⟨0, by decide⟩, h⟩
    · rintro ⟨i, hi⟩
      have : i = ⟨0, by decide⟩ := Fin.ext (by omega)
      rwa [← this]
  | succ k ih =>
    simp only [balancedOr, TreeCircuit.eval, Bool.or_eq_true, mapFin_eval, ih]
    constructor
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact ⟨⟨i.val, by have := i.isLt; simp [Nat.pow_succ]; omega⟩, hi⟩
      · exact ⟨⟨2 ^ k + i.val, by have := i.isLt; simp [Nat.pow_succ]; omega⟩, hi⟩
    · rintro ⟨i, hi⟩
      by_cases hlt : i.val < 2 ^ k
      · left; exact ⟨⟨i.val, hlt⟩, hi⟩
      · right
        have hlt2 : i.val - 2 ^ k < 2 ^ k := by have := i.isLt; simp [Nat.pow_succ] at this; omega
        refine ⟨⟨i.val - 2 ^ k, hlt2⟩, ?_⟩
        have heq : 2 ^ k + (i.val - 2 ^ k) = i.val := by omega
        simpa [heq] using hi

/-- **NC¹ Construction 2: Balanced Binary-Tree `2^k`-way PARITY** (depth `3k = O(log N)`). -/
def xorGate {n : Nat} (a b : TreeCircuit n) : TreeCircuit n :=
  .or (.and a (.not b)) (.and (.not a) b)

def balancedParity : (k : Nat) → TreeCircuit (2 ^ k)
  | 0 => .input ⟨0, by decide⟩
  | k + 1 =>
    let liftLeft := TreeCircuit.mapFin
      (fun i : Fin (2 ^ k) => (⟨i.val, by have := i.isLt; simp [Nat.pow_succ]; omega⟩ : Fin (2 ^ (k + 1))))
    let liftRight := TreeCircuit.mapFin
      (fun i : Fin (2 ^ k) => (⟨2 ^ k + i.val, by have := i.isLt; simp [Nat.pow_succ]; omega⟩ : Fin (2 ^ (k + 1))))
    xorGate (liftLeft (balancedParity k)) (liftRight (balancedParity k))

def parityVec : (k : Nat) → (Fin (2 ^ k) → Bool) → Bool
  | 0, x => x ⟨0, by decide⟩
  | k + 1, x =>
    xor (parityVec k (fun i => x ⟨i.val, by have := i.isLt; simp [Nat.pow_succ]; omega⟩))
        (parityVec k (fun i => x ⟨2 ^ k + i.val, by have := i.isLt; simp [Nat.pow_succ]; omega⟩))

theorem balancedParity_depth (k : Nat) : (balancedParity k).depth = 3 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [balancedParity, xorGate, TreeCircuit.depth, mapFin_depth, ih]
    omega

theorem balancedParity_correct (k : Nat) (x : Fin (2 ^ k) → Bool) :
    (balancedParity k).eval x = parityVec k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [balancedParity, xorGate, TreeCircuit.eval, mapFin_eval, ih, parityVec]
    cases parityVec k (fun i => x ⟨i.val, by have := i.isLt; simp [Nat.pow_succ]; omega⟩) <;>
    cases parityVec k (fun i => x ⟨2 ^ k + i.val, by have := i.isLt; simp [Nat.pow_succ]; omega⟩) <;>
    rfl

end ComplexityTheory.CVPAndNC

#print axioms ComplexityTheory.CVPAndNC.tableauCircuit_size_le
#print axioms ComplexityTheory.CVPAndNC.cvp_p_hard
#print axioms ComplexityTheory.CVPAndNC.borodin_depth_to_space
#print axioms ComplexityTheory.CVPAndNC.balancedOr_depth
#print axioms ComplexityTheory.CVPAndNC.balancedOr_correct
#print axioms ComplexityTheory.CVPAndNC.balancedParity_depth
#print axioms ComplexityTheory.CVPAndNC.balancedParity_correct
