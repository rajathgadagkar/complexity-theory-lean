/-!
# Exponential Quantum Query Separations: Deutsch–Jozsa & Simon's Algorithm

Authors of the original theorems:
  - David Deutsch and Richard Jozsa (1992), "Rapid solution of problems by quantum
    computation", Proc. R. Soc. Lond. A 439, 553–558.
  - Daniel R. Simon (1994/1997), "On the power of quantum computation", FOCS 1994 /
    SIAM J. Comput. 26(5), 1474–1483.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
Before Shor's factoring algorithm, **Deutsch–Jozsa (1992)** and **Simon (1994)**
established the first exponential separations between quantum and classical query
complexity:
- **Deutsch–Jozsa**: Distinguishing constant from balanced Boolean functions
  $f : \{0, 1\}^n \to \{0, 1\}$ takes **1** quantum query (exact) vs. $\ge 2^{n-1} + 1$
  deterministic classical queries.
- **Simon**: Finding a hidden $\mathbb{F}_2$-period $s \in \mathbb{F}_2^n$ ($f(x) = f(x \oplus s)$)
  takes $O(n)$ quantum queries (each measurement yields $y \perp s$) vs. $\Omega(2^{n/2})$
  classical queries.

We formalize both separations in pure integer/Boolean arithmetic:

1. **Deutsch–Jozsa Quantum Exactness & Classical Lower Bound (`deutsch_jozsa_quantum_exact`, `deutsch_jozsa_det_lower_bound`)**:
   - Integer Walsh–Hadamard amplitude at $|0^n\rangle$ is $A_0(f) = \sum_{x \in \{0, 1\}^n} (-1)^{f(x)}$:
     $|A_0(f)| = 2^n$ when $f$ is constant, and $A_0(f) = 0$ when $f$ is balanced.
   - Any deterministic decision tree of depth $d \le 2^{n-1}$ cannot distinguish
     `const false` from a balanced function agreeing with `false` on all $d$ queried inputs.

2. **Simon's Quantum Orthogonality & Classical Collision Lower Bound (`simon_quantum_orthogonality`, `simon_classical_lower_bound`)**:
   - Integer Walsh–Hadamard amplitude at $|y\rangle$ in Simon's circuit is
     $A_y(x_0) \propto (-1)^{\langle y, x_0 \rangle}(1 + (-1)^{\langle y, s \rangle})$,
     so $A_y(x_0) \neq 0 \implies \langle y, s \rangle = 0$.
   - Any classical query list of $q$ distinct inputs forms at most $q(q-1)/2$ XOR pairs
     $x_i \oplus x_j$; whenever $q(q-1)/2 < 2^n - 1$, there exists a nonzero period
     $s \neq 0$ with $x_i \oplus x_j \neq s$ for all queried pairs.
-/

namespace ComplexityTheory.SimonDeutschJozsa

/-! ## Section 1: Binary Hypercube & Walsh–Hadamard Sums -/

def vecEq {n : Nat} (u v : Fin n → Bool) : Bool :=
  (List.finRange n).all (fun i => u i == v i)

theorem vecEq_iff {n : Nat} (u v : Fin n → Bool) :
    vecEq u v = true ↔ u = v := by
  unfold vecEq
  rw [List.all_eq_true]
  constructor
  · intro h
    funext i
    exact beq_iff_eq.mp (h i (List.mem_finRange i))
  · intro h i _
    rw [h]; exact beq_self_eq_true _

def vecIn {n : Nat} (u : Fin n → Bool) (xs : List (Fin n → Bool)) : Bool :=
  xs.any (vecEq u)

theorem vecIn_iff {n : Nat} (u : Fin n → Bool) (xs : List (Fin n → Bool)) :
    vecIn u xs = true ↔ u ∈ xs := by
  unfold vecIn
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x, hx, heq⟩
    rw [vecEq_iff] at heq
    exact heq ▸ hx
  · intro hu
    exact ⟨u, hu, (vecEq_iff u u).mpr rfl⟩

def allVecs : (n : Nat) → List (Fin n → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 =>
    let rest := allVecs n
    rest.map (fun v i => Fin.cases false v i) ++
    rest.map (fun v i => Fin.cases true v i)

theorem allVecs_length (n : Nat) : (allVecs n).length = 2 ^ n := by
  induction n with
  | zero => simp [allVecs]
  | succ n ih => simp [allVecs, ih, Nat.pow_succ]; omega

theorem nodup_map_inj {α β : Type} (f : α → β) (hf : ∀ a b, f a = f b → a = b)
    (l : List α) (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.nodup_cons, List.map_cons] at hnd ⊢
    refine ⟨?_, ih hnd.2⟩
    intro hmem
    simp only [List.mem_map] at hmem
    obtain ⟨b, hb, hfb⟩ := hmem
    exact hnd.1 (hf b a hfb ▸ hb)

theorem allVecs_nodup : ∀ n, (allVecs n).Nodup := by
  intro n
  induction n with
  | zero => simp [allVecs]
  | succ n ih =>
    simp only [allVecs]
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · refine nodup_map_inj _ (fun a b hab => by
        funext i; exact congrFun hab i.succ) _ ih
    · refine nodup_map_inj _ (fun a b hab => by
        funext i; exact congrFun hab i.succ) _ ih
    · intro x hx y hy hxy
      simp only [List.mem_map] at hx hy
      obtain ⟨a, _, rfl⟩ := hx
      obtain ⟨b, _, rfl⟩ := hy
      have := congrFun hxy 0
      simp at this

theorem mem_allVecs : ∀ {n} (v : Fin n → Bool), v ∈ allVecs n := by
  intro n
  induction n with
  | zero =>
    intro v
    simp only [allVecs, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | succ n ih =>
    intro v
    simp only [allVecs, List.mem_append, List.mem_map]
    let v' : Fin n → Bool := fun i => v i.succ
    cases h0 : v 0
    · left
      refine ⟨v', ih v', ?_⟩
      funext i
      refine Fin.cases ?_ (fun j => rfl) i
      exact h0.symm
    · right
      refine ⟨v', ih v', ?_⟩
      funext i
      refine Fin.cases ?_ (fun j => rfl) i
      exact h0.symm

def sumListInt {α : Type} (xs : List α) (f : α → Int) : Int :=
  xs.foldl (fun acc x => acc + f x) 0

theorem sumListInt_ext {α : Type} (xs : List α) (f g : α → Int) (h : ∀ x ∈ xs, f x = g x) :
    sumListInt xs f = sumListInt xs g := by
  unfold sumListInt
  have hgen : ∀ init, xs.foldl (fun acc x => acc + f x) init = xs.foldl (fun acc x => acc + g x) init := by
    induction xs with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons, h x (List.mem_cons_self ..)]
      exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _
  exact hgen 0

theorem sumListInt_const {α : Type} (xs : List α) (c : Int) :
    sumListInt xs (fun _ => c) = (xs.length : Int) * c := by
  unfold sumListInt
  have hgen : ∀ init, xs.foldl (fun acc _ => acc + c) init = init + (xs.length : Int) * c := by
    induction xs with
    | nil => intro _; simp
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons, List.length_cons, Int.natCast_add, Int.natCast_one,
        Int.add_mul, Int.one_mul]
      rw [ih]; omega
  simpa using hgen 0

/-! ## Section 2: Deutsch–Jozsa Quantum Exactness & Classical Lower Bound -/

def signBool (b : Bool) : Int := if b then -1 else 1

def djZeroAmp {n : Nat} (f : (Fin n → Bool) → Bool) : Int :=
  sumListInt (allVecs n) (fun x => signBool (f x))

def IsConstant {n : Nat} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x y, f x = f y

def IsBalanced {n : Nat} (f : (Fin n → Bool) → Bool) : Prop :=
  ((allVecs n).filter (fun x => f x)).length * 2 = 2 ^ n

/-- **Deutsch–Jozsa Quantum Exactness (`deutsch_jozsa_quantum_exact`)**:
    1. If `f` is constant, `|djZeroAmp f| = 2^n` (measuring `0^n` with probability `1`).
    2. If `f` is balanced, `djZeroAmp f = 0` (measuring `0^n` with probability `0`). -/
theorem deutsch_jozsa_quantum_exact {n : Nat} (f : (Fin n → Bool) → Bool) :
    (IsConstant f → djZeroAmp f = 2 ^ n ∨ djZeroAmp f = -(2 ^ n : Int)) ∧
    (IsBalanced f → djZeroAmp f = 0) := by
  constructor
  · intro hconst
    cases h0 : f (fun _ => false)
    · left
      have heq : ∀ x ∈ allVecs n, signBool (f x) = 1 := by
        intro x _
        rw [hconst x (fun _ => false), h0]; rfl
      rw [djZeroAmp, sumListInt_ext _ _ _ heq, sumListInt_const, allVecs_length]
      simp [Int.natCast_pow]
    · right
      have heq : ∀ x ∈ allVecs n, signBool (f x) = -1 := by
        intro x _
        rw [hconst x (fun _ => false), h0]; rfl
      rw [djZeroAmp, sumListInt_ext _ _ _ heq, sumListInt_const, allVecs_length]
      simp [Int.natCast_pow]
  · intro hbal
    have hsplit : ∀ (xs : List (Fin n → Bool)),
        sumListInt xs (fun x => signBool (f x)) =
        ((xs.filter (fun x => !f x)).length : Int) - ((xs.filter (fun x => f x)).length : Int) := by
      intro xs
      induction xs with
      | nil => simp [sumListInt]
      | cons x xs ih =>
        have hcons : sumListInt (x :: xs) (fun y => signBool (f y)) =
            signBool (f x) + sumListInt xs (fun y => signBool (f y)) := by
          unfold sumListInt; simp only [List.foldl_cons]
          have hsh : ∀ (l : List (Fin n → Bool)) (init : Int),
              l.foldl (fun acc y => acc + signBool (f y)) init =
              init + l.foldl (fun acc y => acc + signBool (f y)) 0 := by
            intro l
            induction l with
            | nil => intro _; simp
            | cons z zs ihl =>
              intro init; simp only [List.foldl_cons]
              rw [ihl (init + signBool (f z)), ihl (0 + signBool (f z))]; omega
          rw [hsh xs (0 + signBool (f x))]; omega
        rw [hcons, ih]
        cases hfx : f x <;> simp [signBool, hfx, List.length_cons] <;> omega
    have hlen : (allVecs n).length =
        ((allVecs n).filter (fun x => !f x)).length + ((allVecs n).filter (fun x => f x)).length := by
      have hgen : ∀ (xs : List (Fin n → Bool)),
          xs.length = (xs.filter (fun x => !f x)).length + (xs.filter (fun x => f x)).length := by
        intro xs
        induction xs with
        | nil => simp
        | cons x xs ih =>
          simp only [List.length_cons, List.filter_cons]
          cases f x <;> simp [List.length_cons] <;> omega
      exact hgen (allVecs n)
    rw [djZeroAmp, hsplit (allVecs n)]
    rw [allVecs_length] at hlen
    unfold IsBalanced at hbal
    omega

/-- Deterministic query tree over `Fin n → Bool`. -/
inductive QTree (n : Nat) where
  | leaf (b : Bool)
  | node (q : Fin n → Bool) (t0 t1 : QTree n)

def QTree.eval {n : Nat} (f : (Fin n → Bool) → Bool) : QTree n → Bool
  | .leaf b => b
  | .node q t0 t1 => if f q then t1.eval f else t0.eval f

def QTree.depth {n : Nat} : QTree n → Nat
  | .leaf _ => 0
  | .node _ t0 t1 => max t0.depth t1.depth + 1

def QTree.traceQueries {n : Nat} (f : (Fin n → Bool) → Bool) : QTree n → List (Fin n → Bool)
  | .leaf _ => []
  | .node q t0 t1 => q :: (if f q then t1.traceQueries f else t0.traceQueries f)

theorem traceQueries_length_le_depth {n : Nat} (f : (Fin n → Bool) → Bool) (T : QTree n) :
    (T.traceQueries f).length ≤ T.depth := by
  induction T with
  | leaf _ => simp [QTree.traceQueries, QTree.depth]
  | node q t0 t1 ih0 ih1 =>
    simp only [QTree.traceQueries, QTree.depth, List.length_cons]
    cases f q
    · simp; have := Nat.le_max_left t0.depth t1.depth; omega
    · simp; have := Nat.le_max_right t0.depth t1.depth; omega

theorem qtree_eval_eq_of_agree {n : Nat} (T : QTree n) (f g : (Fin n → Bool) → Bool)
    (h : ∀ q ∈ T.traceQueries f, f q = g q) :
    T.eval f = T.eval g := by
  induction T with
  | leaf b => rfl
  | node q t0 t1 ih0 ih1 =>
    simp only [QTree.eval, QTree.traceQueries] at *
    have hq : f q = g q := h q (List.mem_cons_self ..)
    rw [← hq]
    cases hfq : f q
    · simp; apply ih0; intro y hy; apply h y; exact List.mem_cons_of_mem _ (by simp [hfq, hy])
    · simp; apply ih1; intro y hy; apply h y; exact List.mem_cons_of_mem _ (by simp [hfq, hy])

theorem nodup_subset_length_le {n : Nat} (xs ys : List (Fin n → Bool))
    (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnd
    have hx : x ∈ ys := hsub x (List.mem_cons_self ..)
    let ys' := ys.filter (fun z => !vecEq x z)
    have hsub' : ∀ z ∈ xs, z ∈ ys' := by
      intro z hz
      have hne : z ≠ x := fun heq => hnd.1 (heq ▸ hz)
      have hneq : vecEq x z = false := by
        cases hc : vecEq x z
        · rfl
        · exact absurd ((vecEq_iff x z).mp hc).symm hne
      exact List.mem_filter.mpr ⟨hsub z (List.mem_cons_of_mem _ hz), by simp [hneq]⟩
    have hlt : ys'.length < ys.length := by
      have hpart : ∀ (l : List (Fin n → Bool)),
          l.length = (l.filter (fun z => !vecEq x z)).length + (l.filter (fun z => vecEq x z)).length := by
        intro l
        induction l with
        | nil => simp
        | cons a as ihl =>
          simp only [List.length_cons, List.filter_cons]
          cases vecEq x a <;> simp [List.length_cons] <;> omega
      have hpos : 0 < (ys.filter (fun z => vecEq x z)).length := by
        apply List.length_pos_of_mem
        exact List.mem_filter.mpr ⟨hx, (vecEq_iff x x).mpr rfl⟩
      have hp := hpart ys
      dsimp only [ys']
      omega
    have ih1 := ih ys' hnd.2 hsub'
    simp only [List.length_cons]
    omega

/-- **Deutsch–Jozsa Deterministic Lower Bound (`deutsch_jozsa_det_lower_bound`)**:
    Every deterministic query tree `T` distinguishing `constFalse` from all balanced
    functions has `T.depth ≥ 2^(n - 1) + 1` (for `n ≥ 1`). -/
theorem deutsch_jozsa_det_lower_bound {n : Nat} (hn : 1 ≤ n) (T : QTree n)
    (hconst : T.eval (fun _ => false) = false)
    (hbal : ∀ g : (Fin n → Bool) → Bool, IsBalanced g → T.eval g = true) :
    2 ^ (n - 1) + 1 ≤ T.depth := by
  apply Classical.byContradiction
  intro hnot
  have hd : T.depth ≤ 2 ^ (n - 1) := by omega
  let qs := T.traceQueries (fun _ => false)
  have hqlen : qs.length ≤ 2 ^ (n - 1) :=
    Nat.le_trans (traceQueries_length_le_depth _ T) hd
  let rem := (allVecs n).filter (fun x => !(vecIn x qs))
  have hrem_len : 2 ^ (n - 1) ≤ rem.length := by
    have hpart : (allVecs n).length =
        rem.length + ((allVecs n).filter (fun x => vecIn x qs)).length := by
      have hgen : ∀ (xs : List (Fin n → Bool)),
          xs.length = (xs.filter (fun x => !(vecIn x qs))).length +
            (xs.filter (fun x => vecIn x qs)).length := by
        intro xs
        induction xs with
        | nil => simp
        | cons a as ih =>
          simp only [List.length_cons, List.filter_cons]
          cases vecIn a qs <;> simp [List.length_cons] <;> omega
      exact hgen (allVecs n)
    have hle : ((allVecs n).filter (fun x => vecIn x qs)).length ≤ qs.length := by
      apply nodup_subset_length_le _ _ ((allVecs_nodup n).filter _)
      intro y hy
      exact (vecIn_iff y qs).mp (List.mem_filter.mp hy).2
    rw [allVecs_length] at hpart
    have hpow : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
      have h1 : 2 ^ n = 2 ^ ((n - 1) + 1) := congrArg (2 ^ ·) (by omega)
      rw [h1, Nat.pow_succ]
      omega
    omega
  let ones := rem.take (2 ^ (n - 1))
  have hones_len : ones.length = 2 ^ (n - 1) := by
    simp [ones, List.length_take, Nat.min_eq_left hrem_len]
  have hones_nd : ones.Nodup := ((allVecs_nodup n).filter _).take
  let g : (Fin n → Bool) → Bool := fun x => vecIn x ones
  have hg_bal : IsBalanced g := by
    unfold IsBalanced
    have hfilt : (allVecs n).filter (fun x => g x) =
        (allVecs n).filter (fun x => vecIn x ones) := rfl
    have hle1 : ((allVecs n).filter (fun x => vecIn x ones)).length ≤ ones.length := by
      apply nodup_subset_length_le _ _ ((allVecs_nodup n).filter _)
      intro z hz
      exact (vecIn_iff z ones).mp (List.mem_filter.mp hz).2
    have hle2 : ones.length ≤ ((allVecs n).filter (fun x => vecIn x ones)).length := by
      apply nodup_subset_length_le _ _ hones_nd
      intro z hz
      exact List.mem_filter.mpr ⟨mem_allVecs z, (vecIn_iff z ones).mpr hz⟩
    rw [hfilt]
    have hpow : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
      have h1 : 2 ^ n = 2 ^ ((n - 1) + 1) := congrArg (2 ^ ·) (by omega)
      rw [h1, Nat.pow_succ]
      omega
    omega
  have hg_agree : ∀ q ∈ qs, (fun _ => false) q = g q := by
    intro q hq
    simp only [g]
    cases hc : vecIn q ones
    · rfl
    · exfalso
      have hmem : q ∈ ones := (vecIn_iff q ones).mp hc
      have hrem_mem : q ∈ rem := List.mem_of_mem_take hmem
      have hnot : vecIn q qs = false := by
        have := (List.mem_filter.mp hrem_mem).2
        simpa using this
      have htrue : vecIn q qs = true := (vecIn_iff q qs).mpr hq
      rw [htrue] at hnot; cases hnot
  have heq := qtree_eval_eq_of_agree T (fun _ => false) g hg_agree
  rw [hconst, hbal g hg_bal] at heq
  cases heq

/-! ## Section 3: Simon's Quantum Orthogonality & Classical Collision Lower Bound -/

def f2Dot {n : Nat} (u v : Fin n → Bool) : Bool :=
  (List.finRange n).foldl (fun acc i => xor acc (u i && v i)) false

def f2Xor {n : Nat} (u v : Fin n → Bool) : Fin n → Bool :=
  fun i => xor (u i) (v i)

theorem f2Dot_xor_right {n : Nat} (y x s : Fin n → Bool) :
    f2Dot y (f2Xor x s) = xor (f2Dot y x) (f2Dot y s) := by
  unfold f2Dot f2Xor
  have hgen : ∀ (is : List (Fin n)) (a b : Bool),
      is.foldl (fun acc i => xor acc (y i && xor (x i) (s i))) (xor a b) =
      xor (is.foldl (fun acc i => xor acc (y i && x i)) a)
          (is.foldl (fun acc i => xor acc (y i && s i)) b) := by
    intro is
    induction is with
    | nil => intro a b; simp
    | cons i is ih =>
      intro a b
      simp only [List.foldl_cons]
      have hbit : xor (xor a b) (y i && xor (x i) (s i)) =
          xor (xor a (y i && x i)) (xor b (y i && s i)) := by
        cases y i <;> cases x i <;> cases s i <;> cases a <;> cases b <;> rfl
      rw [hbit, ih]
  exact hgen (List.finRange n) false false

/-- **Simon's Quantum Orthogonality (`simon_quantum_orthogonality`)**:
    In Simon's circuit on a 2-to-1 function with period `s`, each post-query
    two-element coset `{x₀, x₀ ⊕ s}` contributes amplitude
    `(-1)^{⟨y, x₀⟩} + (-1)^{⟨y, x₀ ⊕ s⟩} = (-1)^{⟨y, x₀⟩} (1 + (-1)^{⟨y, s⟩})`
    to outcome `|y⟩`. Whenever `⟨y, s⟩ = true` (i.e. `⟨y, s⟩ = 1 mod 2`), this
    amplitude vanishes identically. -/
theorem simon_quantum_orthogonality {n : Nat} (y x₀ s : Fin n → Bool) :
    let amp := signBool (f2Dot y x₀) + signBool (f2Dot y (f2Xor x₀ s))
    amp ≠ 0 → f2Dot y s = false := by
  intro amp hne
  cases hys : f2Dot y s
  · rfl
  · exfalso
    have hx : f2Dot y (f2Xor x₀ s) = !(f2Dot y x₀) := by
      rw [f2Dot_xor_right, hys]
      cases f2Dot y x₀ <;> rfl
    dsimp only [amp] at hne
    rw [hx] at hne
    cases h0 : f2Dot y x₀ <;> simp [signBool, h0] at hne

def pairXors {n : Nat} : List (Fin n → Bool) → List (Fin n → Bool)
  | [] => []
  | x :: xs => xs.map (f2Xor x) ++ pairXors xs

theorem pairXors_length {n : Nat} (qs : List (Fin n → Bool)) :
    (pairXors qs).length * 2 = qs.length * (qs.length - 1) := by
  induction qs with
  | nil => simp [pairXors]
  | cons x xs ih =>
    simp only [pairXors, List.length_append, List.length_map, List.length_cons]
    rw [Nat.add_mul, ih]
    cases xs with
    | nil => simp
    | cons y ys =>
      simp only [List.length_cons, Nat.add_sub_cancel]
      have h : (ys.length + 1 + 1) * (ys.length + 1) =
          (ys.length + 1) * ys.length + (ys.length + 1) * 2 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_comm _ 2]
        omega
      omega

theorem f2Xor_comm {n : Nat} (x y : Fin n → Bool) : f2Xor x y = f2Xor y x := by
  funext i; exact Bool.xor_comm (x i) (y i)

theorem f2Xor_self {n : Nat} (x : Fin n → Bool) : f2Xor x x = fun _ => false := by
  funext i; exact Bool.xor_self (x i)

theorem mem_pairXors_of_mem_ne {n : Nat} (qs : List (Fin n → Bool)) (x y : Fin n → Bool)
    (hx : x ∈ qs) (hy : y ∈ qs) (hne : x ≠ y) : f2Xor x y ∈ pairXors qs := by
  induction qs with
  | nil => cases hx
  | cons a as ih =>
    simp only [pairXors, List.mem_append, List.mem_map]
    rcases List.mem_cons.mp hx with rfl | hxa <;> rcases List.mem_cons.mp hy with rfl | hya
    · exact absurd rfl hne
    · left; exact ⟨y, hya, rfl⟩
    · left; exact ⟨x, hxa, f2Xor_comm y x⟩
    · right; exact ih hxa hya

theorem exists_not_mem_of_length_lt {n : Nat} (as bs : List (Fin n → Bool))
    (hnd : as.Nodup) (hlt : bs.length < as.length) : ∃ a ∈ as, a ∉ bs := by
  apply Classical.byContradiction
  intro hnot
  have hsub : ∀ a ∈ as, a ∈ bs := fun a ha =>
    Classical.byContradiction (fun h => hnot ⟨a, ha, h⟩)
  have := nodup_subset_length_le as bs hnd hsub
  omega

/-- **Simon's Classical Collision Lower Bound (`simon_classical_lower_bound`)**:
    Given any list `qs` of `q` classical queries in `Fin n → Bool`, whenever
    `q * (q - 1) / 2 + 1 < 2^n`, there exists a nonzero period `s ≠ 0`
    that avoids every queried collision `x_i ⊕ x_j`. -/
theorem simon_classical_lower_bound {n : Nat} (qs : List (Fin n → Bool))
    (hq : qs.length * (qs.length - 1) / 2 + 1 < 2 ^ n) :
    ∃ s : Fin n → Bool, s ≠ (fun _ => false) ∧ ∀ x ∈ qs, ∀ y ∈ qs, f2Xor x y ≠ s := by
  let bad := (fun _ => false) :: pairXors qs
  have hbad_len : bad.length < (allVecs n).length := by
    simp only [bad, List.length_cons]
    have hl := pairXors_length qs
    rw [allVecs_length]
    omega
  obtain ⟨s, _, hs_not⟩ := exists_not_mem_of_length_lt (allVecs n) bad (allVecs_nodup n) hbad_len
  refine ⟨s, ?_, ?_⟩
  · intro heq
    apply hs_not
    rw [heq]
    exact List.mem_cons_self ..
  · intro x hx y hy hxy
    by_cases hne : x = y
    · rw [hne, f2Xor_self] at hxy
      apply hs_not
      rw [← hxy]
      exact List.mem_cons_self ..
    · apply hs_not
      rw [← hxy]
      exact List.mem_cons_of_mem _ (mem_pairXors_of_mem_ne qs x y hx hy hne)

end ComplexityTheory.SimonDeutschJozsa

#print axioms ComplexityTheory.SimonDeutschJozsa.deutsch_jozsa_quantum_exact
#print axioms ComplexityTheory.SimonDeutschJozsa.deutsch_jozsa_det_lower_bound
#print axioms ComplexityTheory.SimonDeutschJozsa.simon_quantum_orthogonality
#print axioms ComplexityTheory.SimonDeutschJozsa.simon_classical_lower_bound
