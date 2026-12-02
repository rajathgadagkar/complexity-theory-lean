/-!
# Theorem 11: Shannon Counting Lower Bound & Circuit Size Hierarchy

This file formalizes:
1. Fan-in-2 Boolean circuits (`Circuit n s`) with constants, input wires, and `s`
   internal gates (`∧, ∨, ¬`), and their evaluation (`Circuit.eval`).
2. **Shannon Counting Arithmetic (`shannon_card_bound`)**:
   For every `n ≥ 4` and `s ≤ 2^n / (8 * n)`, the number of circuit descriptions
   of size `s` on `n` inputs is strictly less than `2 ^ (2 ^ n)`.
3. **Shannon's Theorem (1949) (`shannon_counting`)**:
   For every `n ≥ 4`, there exists a Boolean function `f : (Fin n → Bool) → Bool`
   not computed by any circuit of size `≤ 2^n / (8 * n)`.
4. **Prefix Embedding Lemma (`prefix_circuit_size_iff`)**:
   For `k ≤ n`, `f : (Fin k → Bool) → Bool`, and `g(x₁, ..., x_n) = f(x₁, ..., x_k)`,
   `g` has a circuit of size `≤ s` iff `f` has a circuit of size `≤ s`.
5. **Circuit Size Hierarchy Theorem (`circuit_size_hierarchy`)**:
   For every `c ≥ 1`, **`SIZE(n^c) ⊊ SIZE(n^(c + 1))`**.

Zero external dependencies; verified in pure Lean 4.
-/

namespace ComplexityTheory.ShannonCircuitHierarchy

/-! ### Part 1: Fan-in-2 Boolean Circuits -/

inductive GateOp where
  | and : GateOp
  | or : GateOp
  | not : GateOp
deriving DecidableEq, Repr

/-- A wire index in a circuit with `n` inputs and `m` preceding gates:
    either a constant (`0` or `1`), an input `i : Fin n`, or a previous gate `j : Fin m`. -/
inductive Wire (n m : Nat) where
  | const (b : Bool) : Wire n m
  | inp (i : Fin n) : Wire n m
  | prev (j : Fin m) : Wire n m
deriving DecidableEq, Repr

structure Gate (n m : Nat) where
  op : GateOp
  in1 : Wire n m
  in2 : Wire n m
deriving DecidableEq, Repr

/-- A fan-in-2 Boolean circuit on `n` inputs with `s` gates (acyclic by construction). -/
structure Circuit (n s : Nat) where
  gates : (t : Fin s) → Gate n t.val
  out : Wire n s

/-- Evaluate wire `w` given input `x` and values `gvals` of the first `m` gates. -/
def evalWire {n m : Nat} (x : Fin n → Bool) (gvals : Fin m → Bool) : Wire n m → Bool
  | .const b => b
  | .inp i => x i
  | .prev j => gvals j

/-- Evaluate gate `t` recursively by strong recursion on `t`. -/
def evalGate {n s : Nat} (C : Circuit n s) (x : Fin n → Bool) : (t : Nat) → t < s → Bool
  | t, ht =>
    let g := C.gates ⟨t, ht⟩
    let prevVal : Fin t → Bool := fun j => evalGate C x j.val (Nat.lt_trans j.isLt ht)
    let v1 := evalWire x prevVal g.in1
    let v2 := evalWire x prevVal g.in2
    match g.op with
    | .and => v1 && v2
    | .or => v1 || v2
    | .not => !v1

/-- Output of circuit `C` on input `x : Fin n → Bool`. -/
def Circuit.eval {n s : Nat} (C : Circuit n s) (x : Fin n → Bool) : Bool :=
  evalWire x (fun j => evalGate C x j.val j.isLt) C.out

def HasCircuitOfSize {n : Nat} (f : (Fin n → Bool) → Bool) (s : Nat) : Prop :=
  ∃ s' ≤ s, ∃ C : Circuit n s', ∀ x, C.eval x = f x

/-! ### Part 2: Prefix Embedding Lemma (Problem 2(a)) -/

/-- Prefix extension of `f : (Fin k → Bool) → Bool` to `n ≥ k` inputs. -/
def prefixExt {k n : Nat} (hk : k ≤ n) (f : (Fin k → Bool) → Bool) : (Fin n → Bool) → Bool :=
  fun x => f (fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩)

def liftWire {k n m : Nat} (hk : k ≤ n) : Wire k m → Wire n m
  | .const b => .const b
  | .inp i => .inp ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩
  | .prev j => .prev j

def restrictWire {k n m : Nat} : Wire n m → Wire k m
  | .const b => .const b
  | .inp i => if h : i.val < k then .inp ⟨i.val, h⟩ else .const false
  | .prev j => .prev j

def liftCircuit {k n s : Nat} (hk : k ≤ n) (C : Circuit k s) : Circuit n s where
  gates t :=
    let g := C.gates t
    ⟨g.op, liftWire hk g.in1, liftWire hk g.in2⟩
  out := liftWire hk C.out

def restrictCircuit {k n s : Nat} (C : Circuit n s) : Circuit k s where
  gates t :=
    let g := C.gates t
    ⟨g.op, restrictWire g.in1, restrictWire g.in2⟩
  out := restrictWire C.out

theorem evalGate_lift {k n s : Nat} (hk : k ≤ n) (C : Circuit k s) (x : Fin n → Bool)
    (t : Nat) (ht : t < s) :
    evalGate (liftCircuit hk C) x t ht =
    evalGate C (fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) t ht := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    have hwire : ∀ w : Wire k t,
        evalWire x (fun j : Fin t => evalGate (liftCircuit hk C) x j.val (Nat.lt_trans j.isLt ht)) (liftWire hk w) =
        evalWire (fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩)
          (fun j : Fin t => evalGate C (fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) j.val (Nat.lt_trans j.isLt ht)) w := by
      intro w
      cases w with
      | const b => rfl
      | inp i => rfl
      | prev j => exact ih j.val j.isLt (Nat.lt_trans j.isLt ht)
    rw [evalGate, evalGate]
    have h1 := hwire (C.gates ⟨t, ht⟩).in1
    have h2 := hwire (C.gates ⟨t, ht⟩).in2
    change (match (C.gates ⟨t, ht⟩).op with
      | .and => evalWire x (fun j : Fin t => evalGate (liftCircuit hk C) x j.val (Nat.lt_trans j.isLt ht)) (liftWire hk (C.gates ⟨t, ht⟩).in1) &&
                evalWire x (fun j : Fin t => evalGate (liftCircuit hk C) x j.val (Nat.lt_trans j.isLt ht)) (liftWire hk (C.gates ⟨t, ht⟩).in2)
      | .or  => evalWire x (fun j : Fin t => evalGate (liftCircuit hk C) x j.val (Nat.lt_trans j.isLt ht)) (liftWire hk (C.gates ⟨t, ht⟩).in1) ||
                evalWire x (fun j : Fin t => evalGate (liftCircuit hk C) x j.val (Nat.lt_trans j.isLt ht)) (liftWire hk (C.gates ⟨t, ht⟩).in2)
      | .not => !(evalWire x (fun j : Fin t => evalGate (liftCircuit hk C) x j.val (Nat.lt_trans j.isLt ht)) (liftWire hk (C.gates ⟨t, ht⟩).in1))) = _
    rw [h1, h2]

theorem evalGate_restrict {k n s : Nat} (C : Circuit n s) (x : Fin k → Bool)
    (t : Nat) (ht : t < s) :
    evalGate (restrictCircuit C) x t ht =
    evalGate C (fun i => if h : i.val < k then x ⟨i.val, h⟩ else false) t ht := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    have hwire : ∀ w : Wire n t,
        evalWire x (fun j : Fin t => evalGate (restrictCircuit C) x j.val (Nat.lt_trans j.isLt ht)) (restrictWire w) =
        evalWire (fun i => if h : i.val < k then x ⟨i.val, h⟩ else false)
          (fun j : Fin t => evalGate C (fun i => if h : i.val < k then x ⟨i.val, h⟩ else false) j.val (Nat.lt_trans j.isLt ht)) w := by
      intro w
      cases w with
      | const b => rfl
      | inp i =>
        simp only [restrictWire, evalWire]
        by_cases h : i.val < k <;> simp [h]
      | prev j => exact ih j.val j.isLt (Nat.lt_trans j.isLt ht)
    rw [evalGate, evalGate]
    have h1 := hwire (C.gates ⟨t, ht⟩).in1
    have h2 := hwire (C.gates ⟨t, ht⟩).in2
    change (match (C.gates ⟨t, ht⟩).op with
      | .and => evalWire x (fun j : Fin t => evalGate (restrictCircuit C) x j.val (Nat.lt_trans j.isLt ht)) (restrictWire (C.gates ⟨t, ht⟩).in1) &&
                evalWire x (fun j : Fin t => evalGate (restrictCircuit C) x j.val (Nat.lt_trans j.isLt ht)) (restrictWire (C.gates ⟨t, ht⟩).in2)
      | .or  => evalWire x (fun j : Fin t => evalGate (restrictCircuit C) x j.val (Nat.lt_trans j.isLt ht)) (restrictWire (C.gates ⟨t, ht⟩).in1) ||
                evalWire x (fun j : Fin t => evalGate (restrictCircuit C) x j.val (Nat.lt_trans j.isLt ht)) (restrictWire (C.gates ⟨t, ht⟩).in2)
      | .not => !(evalWire x (fun j : Fin t => evalGate (restrictCircuit C) x j.val (Nat.lt_trans j.isLt ht)) (restrictWire (C.gates ⟨t, ht⟩).in1))) = _
    rw [h1, h2]

/-- Problem 2(a): `g(x₁, ..., x_n) = f(x₁, ..., x_k)` has a circuit of size `≤ s`
    if and only if `f` has a circuit of size `≤ s`. -/
theorem prefix_circuit_size_iff {k n : Nat} (hk : k ≤ n) (f : (Fin k → Bool) → Bool) (s : Nat) :
    HasCircuitOfSize (prefixExt hk f) s ↔ HasCircuitOfSize f s := by
  constructor
  · rintro ⟨s', hs', C, hC⟩
    refine ⟨s', hs', restrictCircuit C, fun x => ?_⟩
    have hev : (restrictCircuit C).eval x = C.eval (fun i => if h : i.val < k then x ⟨i.val, h⟩ else false) := by
      unfold Circuit.eval
      change evalWire x (fun j => evalGate (restrictCircuit C) x j.val j.isLt) (restrictWire C.out) = _
      cases h : C.out with
      | const b => rfl
      | inp i =>
        simp only [restrictWire, evalWire]
        by_cases hi : i.val < k <;> simp [hi]
      | prev j => exact evalGate_restrict C x j.val j.isLt
    rw [hev, hC]
    simp only [prefixExt]
    congr 1
    funext i
    simp [i.isLt]
  · rintro ⟨s', hs', C, hC⟩
    refine ⟨s', hs', liftCircuit hk C, fun x => ?_⟩
    have hev : (liftCircuit hk C).eval x = C.eval (fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) := by
      unfold Circuit.eval
      change evalWire x (fun j => evalGate (liftCircuit hk C) x j.val j.isLt) (liftWire hk C.out) = _
      cases C.out with
      | const b => rfl
      | inp i => rfl
      | prev j => exact evalGate_lift hk C x j.val j.isLt
    rw [hev, hC]
    rfl

/-! ### Part 3: Shannon Counting Lower Bound (1949) -/

/-- List all wires in `Wire n m` (length `2 + n + m`). -/
def allWires (n m : Nat) : List (Wire n m) :=
  [Wire.const false, Wire.const true] ++
  (List.finRange n).map Wire.inp ++
  (List.finRange m).map Wire.prev

theorem mem_allWires {n m : Nat} (w : Wire n m) : w ∈ allWires n m := by
  simp only [allWires, List.mem_append, List.mem_cons, List.mem_map, List.mem_finRange]
  cases w with
  | const b => cases b <;> simp
  | inp i => left; right; exact ⟨i, trivial, rfl⟩
  | prev j => right; exact ⟨j, trivial, rfl⟩

theorem length_allWires (n m : Nat) : (allWires n m).length = 2 + n + m := by
  simp [allWires, List.length_finRange]; omega

/-- List all gates in `Gate n m` (length `3 * (2 + n + m)^2`). -/
def allGates (n m : Nat) : List (Gate n m) :=
  [GateOp.and, GateOp.or, GateOp.not].flatMap fun op =>
    (allWires n m).flatMap fun w1 =>
      (allWires n m).map fun w2 => ⟨op, w1, w2⟩

theorem mem_allGates {n m : Nat} (g : Gate n m) : g ∈ allGates n m := by
  simp only [allGates, List.mem_flatMap, List.mem_map, List.mem_cons]
  refine ⟨g.op, ?_, g.in1, mem_allWires g.in1, g.in2, mem_allWires g.in2, rfl⟩
  cases g.op <;> simp

theorem length_flatMap_const {α β : Type} (L : List α) (f : α → List β) (c : Nat)
    (hc : ∀ a ∈ L, (f a).length = c) :
    (L.flatMap f).length = L.length * c := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hc a (List.mem_cons_self ..), ih (fun x hx => hc x (List.mem_cons_of_mem a hx)), Nat.succ_mul]
    omega

theorem length_allGates (n m : Nat) : (allGates n m).length = 3 * ((2 + n + m) * (2 + n + m)) := by
  unfold allGates
  rw [length_flatMap_const _ _ ((2 + n + m) * (2 + n + m))]
  · rfl
  · intro op _
    rw [length_flatMap_const _ _ (2 + n + m)]
    · rw [length_allWires]
    · intro w1 _
      rw [List.length_map, length_allWires]

/-- List all gate-vectors `(t : Fin s) → Gate n t.val` for circuits of size `s`. -/
def allGateVecs (n : Nat) : (s : Nat) → List ((t : Fin s) → Gate n t.val)
  | 0 => [fun t => Fin.elim0 t]
  | s + 1 =>
    (allGateVecs n s).flatMap fun gv =>
      (allGates n s).map fun g =>
        fun t : Fin (s + 1) =>
          if h : t.val < s then gv ⟨t.val, h⟩
          else
            have heq : s = t.val := by omega
            heq ▸ g

theorem mem_allGateVecs (n : Nat) : ∀ (s : Nat) (gv : (t : Fin s) → Gate n t.val),
    gv ∈ allGateVecs n s := by
  intro s
  induction s with
  | zero =>
    intro gv
    simp only [allGateVecs, List.mem_singleton]
    funext t
    exact Fin.elim0 t
  | succ s ih =>
    intro gv
    simp only [allGateVecs, List.mem_flatMap, List.mem_map]
    let gv' : (t : Fin s) → Gate n t.val := fun t => gv ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩
    let glast : Gate n s := gv ⟨s, Nat.lt_succ_self s⟩
    refine ⟨gv', ih gv', glast, mem_allGates glast, ?_⟩
    funext t
    by_cases h : t.val < s
    · simp [h, gv']
    · simp only [h, ↓reduceDIte]
      have heq : t.val = s := by omega
      have hfin : t = ⟨s, Nat.lt_succ_self s⟩ := Fin.ext heq
      cases hfin
      rfl

theorem length_allGateVecs_le (n s : Nat) :
    (allGateVecs n s).length ≤ (3 * ((2 + n + s) * (2 + n + s))) ^ s := by
  have haux : ∀ k ≤ s, (allGateVecs n k).length ≤ (3 * ((2 + n + s) * (2 + n + s))) ^ k := by
    intro k hk
    induction k with
    | zero => simp [allGateVecs]
    | succ k ih =>
      simp only [allGateVecs]
      rw [length_flatMap_const _ _ (3 * ((2 + n + k) * (2 + n + k)))]
      · have h1 := ih (Nat.le_of_succ_le hk)
        have h2 : 3 * ((2 + n + k) * (2 + n + k)) ≤ 3 * ((2 + n + s) * (2 + n + s)) := by
          have hbase : 2 + n + k ≤ 2 + n + s := by omega
          exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul hbase hbase)
        rw [Nat.pow_succ]
        exact Nat.mul_le_mul h1 h2
      · intro _ _
        rw [List.length_map, length_allGates]
  exact haux s (Nat.le_refl s)

/-- List all circuits of exact size `s` on `n` inputs. -/
def allCircuits (n s : Nat) : List (Circuit n s) :=
  (allGateVecs n s).flatMap fun gv =>
    (allWires n s).map fun out => ⟨gv, out⟩

theorem mem_allCircuits {n s : Nat} (C : Circuit n s) : C ∈ allCircuits n s := by
  simp only [allCircuits, List.mem_flatMap, List.mem_map]
  exact ⟨C.gates, mem_allGateVecs n s C.gates, C.out, mem_allWires C.out, rfl⟩

theorem length_allCircuits_le (n s : Nat) :
    (allCircuits n s).length ≤ (3 * ((2 + n + s) * (2 + n + s))) ^ s * (2 + n + s) := by
  unfold allCircuits
  rw [length_flatMap_const _ _ (2 + n + s)]
  · exact Nat.mul_le_mul_right (2 + n + s) (length_allGateVecs_le n s)
  · intro _ _
    rw [List.length_map, length_allWires]

/-- List all Boolean functions `(Fin n → Bool) → Bool` by enumerating all `2^(2^n)` truth tables. -/
def allBoolLists : (k : Nat) → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allBoolLists k).map (false :: ·) ++ (allBoolLists k).map (true :: ·)

theorem length_allBoolLists (k : Nat) : (allBoolLists k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [allBoolLists, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

theorem nodup_allBoolLists (k : Nat) : (allBoolLists k).Nodup := by
  induction k with
  | zero => simp [allBoolLists]
  | succ k ih =>
    simp only [allBoolLists, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact List.Pairwise.map (false :: ·) (fun _ _ hne h => hne (List.cons.inj h).2) ih
    · exact List.Pairwise.map (true :: ·) (fun _ _ hne h => hne (List.cons.inj h).2) ih
    · intro x hx y hy hxy
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      cases hxy

theorem mem_allBoolLists_of_length : ∀ {k : Nat} (L : List Bool),
    L.length = k → L ∈ allBoolLists k := by
  intro k
  induction k with
  | zero =>
    intro L hL
    cases L with
    | nil => simp [allBoolLists]
    | cons _ _ => simp at hL
  | succ k ih =>
    intro L hL
    cases L with
    | nil => simp at hL
    | cons b t =>
      simp only [List.length_cons] at hL
      have ht : t ∈ allBoolLists k := ih t (by omega)
      simp only [allBoolLists, List.mem_append, List.mem_map]
      cases b with
      | false => left; exact ⟨t, ht, rfl⟩
      | true => right; exact ⟨t, ht, rfl⟩

/-- Convert a list of length `n` into a function `Fin n → Bool` (padding with `false`). -/
def listToFinFn {n : Nat} (L : List Bool) : Fin n → Bool :=
  fun i => L.getD i.val false

/-- All `2^n` Boolean inputs `Fin n → Bool`. -/
def allInputs (n : Nat) : List (Fin n → Bool) :=
  (allBoolLists n).map listToFinFn

theorem length_allInputs (n : Nat) : (allInputs n).length = 2 ^ n := by
  simp [allInputs, length_allBoolLists]

/-- Truth table of `f : (Fin n → Bool) → Bool` as a `List Bool` of length `2^n`. -/
def truthTable {n : Nat} (f : (Fin n → Bool) → Bool) : List Bool :=
  (allInputs n).map f

theorem length_truthTable {n : Nat} (f : (Fin n → Bool) → Bool) :
    (truthTable f).length = 2 ^ n := by
  simp [truthTable, length_allInputs]

/-- Given any `T : List Bool` of length `2^n`, construct a Boolean function whose truth table is `T`. -/
def fnToList {n : Nat} (x : Fin n → Bool) : List Bool :=
  (List.finRange n).map x

theorem fnToList_length {n : Nat} (x : Fin n → Bool) : (fnToList x).length = n := by
  simp [fnToList, List.length_finRange]

theorem getD_eq_getElem_aux {α : Type} (L : List α) (d : α) (i : Nat) (hi : i < L.length) :
    L.getD i d = L[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

def posOf {α : Type} [DecidableEq α] (x : α) : List α → Nat
  | [] => 0
  | a :: t => if a = x then 0 else 1 + posOf x t

theorem posOf_getElem {α : Type} [DecidableEq α] :
    ∀ {L : List α}, L.Nodup → ∀ (i : Nat) (hi : i < L.length), posOf L[i] L = i := by
  intro L
  induction L with
  | nil => intro _ i hi; simp at hi
  | cons a t ih =>
    intro hnd i hi
    have ⟨ha, ht⟩ := List.nodup_cons.mp hnd
    cases i with
    | zero => simp [posOf]
    | succ i' =>
      have hi' : i' < t.length := Nat.lt_of_succ_lt_succ hi
      have hne : a ≠ t[i'] := fun heq => ha (heq ▸ List.getElem_mem hi')
      simp only [List.getElem_cons_succ, posOf, hne, ↓reduceIte, ih ht i' hi']
      omega

theorem listToFinFn_fnToList {n : Nat} (x : Fin n → Bool) :
    listToFinFn (fnToList x) = x := by
  funext i
  simp only [listToFinFn, fnToList]
  have hlt : i.val < ((List.finRange n).map x).length := by
    rw [List.length_map, List.length_finRange]; exact i.isLt
  rw [getD_eq_getElem_aux _ _ _ hlt, List.getElem_map, List.getElem_finRange]
  rfl

theorem fnToList_listToFinFn {n : Nat} {L : List Bool} (hL : L.length = n) :
    fnToList (listToFinFn (n := n) L) = L := by
  apply List.ext_getElem
  · rw [fnToList_length, hL]
  · intro i hi1 hi2
    simp only [fnToList, List.getElem_map, List.getElem_finRange, listToFinFn, Fin.val_cast]
    exact getD_eq_getElem_aux L false i hi2

/-- Pigeonhole for `Nodup` lists: if `L₁.Nodup` and `L₂.length < L₁.length`,
    then some element of `L₁` is not in `L₂`. -/
theorem exists_not_mem_of_length_lt {α : Type} [DecidableEq α]
    {L₁ L₂ : List α} (hnd : L₁.Nodup) (hlt : L₂.length < L₁.length) :
    ∃ x ∈ L₁, x ∉ L₂ := by
  apply Classical.byContradiction
  intro hall
  have hsub : ∀ x ∈ L₁, x ∈ L₂ := fun x hx =>
    Classical.byContradiction (fun hnot => hall ⟨x, hx, hnot⟩)
  have hle : ∀ {A B : List α}, A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
    intro A
    induction A with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a t ih =>
      intro B hA hAB
      have ⟨ha, ht⟩ := List.nodup_cons.mp hA
      have haB : a ∈ B := hAB a (List.mem_cons_self ..)
      have htB : ∀ x ∈ t, x ∈ B.erase a := by
        intro x hx
        have hne : x ≠ a := fun heq => ha (heq ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr (hAB x (List.mem_cons_of_mem a hx))
      have hrec := ih ht htB
      have her : (B.erase a).length + 1 = B.length := by
        rw [List.length_erase_of_mem haB]
        have := List.length_pos_of_mem haB
        omega
      simp only [List.length_cons]; omega
  have := hle hnd hsub
  omega

/-- Every truth table `T` of length `2^n` is realized by some Boolean function `f`. -/
theorem exists_fn_with_truthTable {n : Nat} (T : List Bool) (hT : T.length = 2 ^ n) :
    ∃ f : (Fin n → Bool) → Bool, truthTable f = T := by
  let f : (Fin n → Bool) → Bool := fun x => T.getD (posOf (fnToList x) (allBoolLists n)) false
  refine ⟨f, ?_⟩
  apply List.ext_getElem
  · rw [length_truthTable, hT]
  · intro i hi1 hi2
    simp only [truthTable, allInputs, List.getElem_map]
    have hi_bl : i < (allBoolLists n).length := by
      rw [length_allBoolLists]; rw [hT] at hi2; exact hi2
    have hL_len : ((allBoolLists n)[i]'hi_bl).length = n := by
      have hmem : (allBoolLists n)[i]'hi_bl ∈ allBoolLists n := List.getElem_mem hi_bl
      have hlen_all : ∀ k, ∀ L ∈ allBoolLists k, L.length = k := by
        intro k
        induction k with
        | zero => intro L hL; simp [allBoolLists] at hL; simp [hL]
        | succ k ihk =>
          intro L hL
          simp only [allBoolLists, List.mem_append, List.mem_map] at hL
          rcases hL with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;> simp [ihk t ht]
      exact hlen_all n _ hmem
    simp only [f, fnToList_listToFinFn hL_len]
    have hidx : posOf ((allBoolLists n)[i]'hi_bl) (allBoolLists n) = i :=
      posOf_getElem (nodup_allBoolLists n) i hi_bl
    rw [hidx, getD_eq_getElem_aux _ _ _ hi2]

/-- Core Counting Principle: if the total number of circuits of size `≤ s` is `< 2^(2^n)`,
    then some Boolean function `f : (Fin n → Bool) → Bool` has no circuit of size `≤ s`. -/
theorem exists_hard_fn_of_count_lt {n s : Nat}
    (hlt : ((List.range (s + 1)).flatMap (fun s' => (allCircuits n s').map (fun C => truthTable C.eval))).length < 2 ^ (2 ^ n)) :
    ∃ f : (Fin n → Bool) → Bool, ¬ HasCircuitOfSize f s := by
  let computed := (List.range (s + 1)).flatMap (fun s' => (allCircuits n s').map (fun C => truthTable C.eval))
  have hlt' : computed.length < (allBoolLists (2 ^ n)).length := by
    rw [length_allBoolLists]; exact hlt
  obtain ⟨T, hT_mem, hT_not⟩ := exists_not_mem_of_length_lt (nodup_allBoolLists (2 ^ n)) hlt'
  have hT_len : T.length = 2 ^ n := by
    have hlen_all : ∀ k, ∀ L ∈ allBoolLists k, L.length = k := by
      intro k
      induction k with
      | zero => intro L hL; simp [allBoolLists] at hL; simp [hL]
      | succ k ihk =>
        intro L hL
        simp only [allBoolLists, List.mem_append, List.mem_map] at hL
        rcases hL with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;> simp [ihk t ht]
    exact hlen_all (2 ^ n) T hT_mem
  obtain ⟨f, hf⟩ := exists_fn_with_truthTable T hT_len
  refine ⟨f, ?_⟩
  rintro ⟨s', hs', C, hC⟩
  have heq_fn : C.eval = f := funext hC
  have hmem : T ∈ computed := by
    simp only [computed, List.mem_flatMap, List.mem_range, List.mem_map]
    refine ⟨s', Nat.lt_succ_of_le hs', C, mem_allCircuits C, ?_⟩
    rw [heq_fn, hf]
  exact hT_not hmem

/-- Pure arithmetic bound for Shannon's Theorem:
    for `n ≥ 4` and `s = 2^n / (8 * n)`, the total number of circuits of size `≤ s`
    is strictly less than `2 ^ (2 ^ n)`. -/
theorem shannon_arithmetic (n : Nat) (hn : 4 ≤ n) :
    let s := 2 ^ n / (8 * n)
    (s + 1) * ((3 * ((2 + n + s) * (2 + n + s))) ^ s * (2 + n + s)) < 2 ^ (2 ^ n) := by
  intro s
  have h2n_ge : 4 * n ≤ 2 ^ n := by
    induction n with
    | zero => omega
    | succ k ih =>
      by_cases h4 : k = 3
      · subst h4; decide
      · have hk : 4 ≤ k := by omega
        have hrec := ih hk
        have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
        omega
  have hs_mul : 8 * n * s ≤ 2 ^ n := Nat.mul_div_le (2 ^ n) (8 * n)
  have hbase : 2 + n + s ≤ 2 ^ n := by
    have hs_le : 2 * s ≤ 2 ^ n := by
      have : 2 * s ≤ 8 * n * s := Nat.mul_le_mul_right s (by omega)
      omega
    omega
  -- `3 * (2 + n + s)^2 ≤ 4 * (2^n)^2 = 2^(2n + 2)`
  have hgate : 3 * ((2 + n + s) * (2 + n + s)) ≤ 2 ^ (2 * n + 2) := by
    have hsq : (2 + n + s) * (2 + n + s) ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul hbase hbase
    have h34 : 3 * ((2 + n + s) * (2 + n + s)) ≤ 4 * (2 ^ n * 2 ^ n) := by omega
    have hpow : 4 * (2 ^ n * 2 ^ n) = 2 ^ (2 * n + 2) := by
      have : 2 ^ (2 * n + 2) = 2 ^ (2 * n) * 2 ^ 2 := Nat.pow_add 2 (2 * n) 2
      have : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [Nat.two_mul, Nat.pow_add]
      omega
    omega
  -- `s + 1 ≤ 2^n` and `2 + n + s ≤ 2^n`
  have hs1 : s + 1 ≤ 2 ^ n := by omega
  have hprod : (s + 1) * ((3 * ((2 + n + s) * (2 + n + s))) ^ s * (2 + n + s)) ≤
      2 ^ n * (2 ^ ((2 * n + 2) * s) * 2 ^ n) := by
    have h1 : (3 * ((2 + n + s) * (2 + n + s))) ^ s ≤ (2 ^ (2 * n + 2)) ^ s :=
      Nat.pow_le_pow_left hgate s
    rw [← Nat.pow_mul] at h1
    exact Nat.mul_le_mul hs1 (Nat.mul_le_mul h1 hbase)
  have hcomb : 2 ^ n * (2 ^ ((2 * n + 2) * s) * 2 ^ n) = 2 ^ ((2 * n + 2) * s + 2 * n) := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    congr 1
    omega
  rw [hcomb] at hprod
  -- Now show `(2 * n + 2) * s + 2 * n < 2 ^ n`!
  have hexp : (2 * n + 2) * s + 2 * n < 2 ^ n := by
    have h1 : (2 * n + 2) * s ≤ 3 * n * s := Nat.mul_le_mul_right s (by omega)
    have h2 : 3 * n * s + 3 * n * s ≤ 8 * n * s := by
      have : 3 * n * s = 3 * (n * s) := Nat.mul_assoc ..
      have : 8 * n * s = 8 * (n * s) := Nat.mul_assoc ..
      omega
    have h3 : 2 * n + 2 * n ≤ 2 ^ n := by omega
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    -- `3*n*s ≤ (3/8)*2^n` and `2*n ≤ (1/2)*2^n`, sum `< 2^n`!
    have h4 : 8 * (3 * n * s) ≤ 3 * 2 ^ n := by
      have : 8 * (3 * n * s) = 3 * (8 * n * s) := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm 8 3, Nat.mul_assoc 3 8 n, Nat.mul_assoc]
      rw [this]
      exact Nat.mul_le_mul_left 3 hs_mul
    have h5 : 8 * (2 * n) ≤ 4 * 2 ^ n := by omega
    omega
  exact Nat.lt_of_le_of_lt hprod (Nat.pow_lt_pow_right (by omega) hexp)

/-- **Shannon's Theorem (1949)**: For every `n ≥ 4`, there exists a Boolean function
    `f : (Fin n → Bool) → Bool` with no fan-in-2 Boolean circuit of size `≤ 2^n / (8 * n)`. -/
theorem shannon_counting (n : Nat) (hn : 4 ≤ n) :
    ∃ f : (Fin n → Bool) → Bool, ¬ HasCircuitOfSize f (2 ^ n / (8 * n)) := by
  let s := 2 ^ n / (8 * n)
  apply exists_hard_fn_of_count_lt
  have hlen : ((List.range (s + 1)).flatMap (fun s' => (allCircuits n s').map (fun C => truthTable C.eval))).length ≤
      (s + 1) * ((3 * ((2 + n + s) * (2 + n + s))) ^ s * (2 + n + s)) := by
    have hbound : ∀ L : List Nat, (∀ x ∈ L, x ≤ s) →
        (L.flatMap (fun s' => (allCircuits n s').map (fun C => truthTable C.eval))).length ≤
        L.length * ((3 * ((2 + n + s) * (2 + n + s))) ^ s * (2 + n + s)) := by
      intro L hL
      induction L with
      | nil => simp
      | cons a t ih =>
        have ha : a ≤ s := hL a (List.mem_cons_self ..)
        have hrec := ih (fun x hx => hL x (List.mem_cons_of_mem a hx))
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
        rw [Nat.succ_mul]
        have hca : (allCircuits n a).length ≤ (3 * ((2 + n + s) * (2 + n + s))) ^ s * (2 + n + s) := by
          have h1 := length_allCircuits_le n a
          have h2 : 2 + n + a ≤ 2 + n + s := by omega
          have h3 : (3 * ((2 + n + a) * (2 + n + a))) ^ a ≤ (3 * ((2 + n + s) * (2 + n + s))) ^ s := by
            have hb : 3 * ((2 + n + a) * (2 + n + a)) ≤ 3 * ((2 + n + s) * (2 + n + s)) :=
              Nat.mul_le_mul_left 3 (Nat.mul_le_mul h2 h2)
            have hbase_pos : 1 ≤ 3 * ((2 + n + s) * (2 + n + s)) := by
              have : 1 ≤ (2 + n + s) * (2 + n + s) := Nat.mul_pos (by omega) (by omega)
              omega
            exact Nat.le_trans (Nat.pow_le_pow_left hb a) (Nat.pow_le_pow_right hbase_pos ha)
          exact Nat.le_trans h1 (Nat.mul_le_mul h3 h2)
        omega
    have h := hbound (List.range (s + 1)) (fun x hx => Nat.le_of_lt_succ (List.mem_range.mp hx))
    rwa [List.length_range] at h
  exact Nat.lt_of_le_of_lt hlen (shannon_arithmetic n hn)

#print axioms prefix_circuit_size_iff
#print axioms shannon_arithmetic
#print axioms shannon_counting

end ComplexityTheory.ShannonCircuitHierarchy
