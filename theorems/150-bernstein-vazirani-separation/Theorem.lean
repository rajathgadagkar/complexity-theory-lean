/-
  Theorem 150: Bernstein–Vazirani Algorithm — 1 Quantum Query vs. n Classical Queries (1993)
  ==========================================================================================
  Zero-dependency pure Lean 4 formalization (`leanprover/lean4:v4.36.0`).

  Formalizes the exact black-box oracle separation between quantum and classical
  deterministic query complexity for the hidden-inner-product problem (Bernstein–Vazirani 1993):
    1. `bv_quantum_one_query`:
       Applying `H^{⊗n}`, a SINGLE phase-oracle query `O_s |x⟩ = (-1)^⟨s, x⟩ |x⟩`,
       and `H^{⊗n}` to `|0^n⟩` produces exact scaled amplitude `2^n` at basis state
       `|s⟩` and `0` at every basis state `|y⟩` with `y ≠ s` — recovering `s ∈ {0,1}^n`
       with certainty in 1 quantum query.
    2. `bv_classical_query_lower_bound`:
       Every deterministic classical query algorithm (decision tree) of depth `q < n`
       making at most `q` queries to `f_s(x) = ⟨s, x⟩ mod 2` fails to distinguish
       some pair of distinct hidden strings `s₁ ≠ s₂ ∈ {0,1}^n`, proving `D_Q(BV_n) ≥ n`.
-/

namespace ComplexityTheory.BernsteinVazirani

/-! ### 1. Exact 1-Query Quantum Bernstein–Vazirani Algorithm -/

/-- Constructive decidable equality on `Fin n → Bool`. -/
instance instDecidableEqBits (n : Nat) : DecidableEq (Fin n → Bool) := fun x y =>
  if h : (List.finRange n).all (fun i => x i == y i) then
    isTrue (by
      funext i
      rw [List.all_eq_true] at h
      exact beq_iff_eq.mp (h i (List.mem_finRange i)))
  else
    isFalse (by
      intro heq; apply h; rw [List.all_eq_true]
      intro i _; subst heq; exact beq_self_eq_true _)

/-- Sum of an integer function over the Boolean hypercube `{0, 1}^n`. -/
def cubeSum : (n : Nat) → ((Fin n → Bool) → Int) → Int
  | 0, f => f (fun i => Fin.elim0 i)
  | n + 1, f =>
    cubeSum n (fun x => f (Fin.cases false x)) +
    cubeSum n (fun x => f (Fin.cases true x))

theorem cubeSum_mul_const : ∀ (n : Nat) (c : Int) (f : (Fin n → Bool) → Int),
    cubeSum n (fun x => c * f x) = c * cubeSum n f
  | 0, _, _ => rfl
  | n + 1, c, f => by simp only [cubeSum]; rw [cubeSum_mul_const n, cubeSum_mul_const n, Int.mul_add]

/-- Phase factor `(-1)^⟨x, y⟩ ∈ {-1, +1}`. -/
def phase : (n : Nat) → (Fin n → Bool) → (Fin n → Bool) → Int
  | 0, _, _ => 1
  | n + 1, x, y =>
    (if x 0 && y 0 then -1 else 1) * phase n (fun i => x i.succ) (fun i => y i.succ)

/-- Exact integer-scaled final amplitude of the 1-query Bernstein–Vazirani circuit
    `H^{⊗n} O_s H^{⊗n} |0^n⟩` at computational basis state `|y⟩` (scaled by `2^n`). -/
def bvFinalAmplitude (n : Nat) (s y : Fin n → Bool) : Int :=
  cubeSum n (fun x => phase n s x * phase n x y)

theorem phase_symm : ∀ (n : Nat) (x y : Fin n → Bool), phase n x y = phase n y x
  | 0, _, _ => rfl
  | n + 1, x, y => by simp only [phase, Bool.and_comm, phase_symm n]

/-- **Bernstein–Vazirani 1-Query Exact Quantum Recovery Theorem (1993)**:
    For every `n : Nat` and hidden string `s ∈ {0, 1}^n`, after a SINGLE query to
    the phase oracle `O_s`, the final amplitude at `|y⟩` is `2^n` if `y = s` and `0`
    for all `y ≠ s`. -/
theorem bv_quantum_one_query : ∀ (n : Nat) (s y : Fin n → Bool),
    bvFinalAmplitude n s y = if s = y then (2 : Int) ^ n else 0
  | 0, s, y => by
    have hsy : s = y := by funext i; exact Fin.elim0 i
    simp [bvFinalAmplitude, cubeSum, phase, hsy]
  | n + 1, s, y => by
    unfold bvFinalAmplitude
    simp only [cubeSum, phase, Fin.cases_zero, Fin.cases_succ, Bool.and_false, Bool.and_true,
               Bool.false_and, Bool.true_and]
    let s' : Fin n → Bool := fun i => s i.succ
    let y' : Fin n → Bool := fun i => y i.succ
    have hrew1 : (fun x : Fin n → Bool =>
        (1 * phase n s' x) * (1 * phase n x y')) =
        (fun x => phase n s' x * phase n x y') := by
      funext x; simp [Int.one_mul]
    have hrew2 : (fun x : Fin n → Bool =>
        ((if s 0 then (-1 : Int) else 1) * phase n s' x) *
        ((if y 0 then (-1 : Int) else 1) * phase n x y')) =
        (fun x => ((if s 0 then (-1 : Int) else 1) * (if y 0 then (-1 : Int) else 1)) *
          (phase n s' x * phase n x y')) := by
      funext x
      rw [Int.mul_assoc, Int.mul_left_comm (phase n s' x), ← Int.mul_assoc]
    change cubeSum n (fun x => (1 * phase n s' x) * (1 * phase n x y')) +
      cubeSum n (fun x => ((if s 0 then (-1 : Int) else 1) * phase n s' x) *
        ((if y 0 then (-1 : Int) else 1) * phase n x y')) =
      if s = y then (2 : Int) ^ (n + 1) else 0
    rw [hrew1, hrew2, cubeSum_mul_const]
    have ih := bv_quantum_one_query n s' y'
    unfold bvFinalAmplitude at ih
    rw [ih]
    cases hs0 : s 0 <;> cases hy0 : y 0 <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · by_cases hsy' : s' = y'
      · have hsy : s = y := by
          funext i; refine Fin.cases ?_ ?_ i
          · rw [hs0, hy0]
          · intro j; exact congrFun hsy' j
        simp only [hsy', hsy, ↓reduceIte, Int.pow_succ]
        rw [Int.mul_comm ((2 : Int) ^ n) 2, Int.two_mul]; omega
      · have hsy : s ≠ y := fun h => hsy' (by funext i; exact congrFun h i.succ)
        simp [hsy', hsy]
    · have hsy : s ≠ y := fun h => by have := congrFun h 0; rw [hs0, hy0] at this; cases this
      simp only [hsy, ↓reduceIte]
      split <;> omega
    · have hsy : s ≠ y := fun h => by have := congrFun h 0; rw [hs0, hy0] at this; cases this
      simp only [hsy, ↓reduceIte]
      split <;> omega
    · by_cases hsy' : s' = y'
      · have hsy : s = y := by
          funext i; refine Fin.cases ?_ ?_ i
          · rw [hs0, hy0]
          · intro j; exact congrFun hsy' j
        simp only [hsy', hsy, ↓reduceIte, Int.pow_succ]
        rw [Int.mul_comm ((2 : Int) ^ n) 2, Int.two_mul]; omega
      · have hsy : s ≠ y := fun h => hsy' (by funext i; exact congrFun h i.succ)
        simp [hsy', hsy]

/-! ### 2. Classical Deterministic `n`-Query Lower Bound -/

/-- Classical Boolean inner-product oracle `f_s(x) = ⟨s, x⟩ mod 2`. -/
def bvOracle : (n : Nat) → (Fin n → Bool) → (Fin n → Bool) → Bool
  | 0, _, _ => false
  | n + 1, s, x => xor (s 0 && x 0) (bvOracle n (fun i => s i.succ) (fun i => x i.succ))

/-- Deterministic classical query decision tree of depth `≤ q` returning a candidate string in `{0,1}^n`. -/
inductive QueryTree (n : Nat) : Nat → Type where
  | leaf (ans : Fin n → Bool) : QueryTree n 0
  | query {q : Nat} (x : Fin n → Bool) (lo hi : QueryTree n q) : QueryTree n (q + 1)

/-- Execution of a deterministic query tree against oracle `f_s`. -/
def QueryTree.run {n : Nat} : {q : Nat} → QueryTree n q → (Fin n → Bool) → (Fin n → Bool)
  | 0, .leaf ans, _ => ans
  | _ + 1, .query x lo hi, s =>
    if bvOracle n s x then hi.run s else lo.run s

/-- List of all possible leaf outputs of a query tree of depth `q`. -/
def QueryTree.leaves {n : Nat} : {q : Nat} → QueryTree n q → List (Fin n → Bool)
  | 0, .leaf ans => [ans]
  | _ + 1, .query _ lo hi => lo.leaves ++ hi.leaves

theorem QueryTree.leaves_length {n : Nat} : ∀ {q : Nat} (T : QueryTree n q),
    T.leaves.length = 2 ^ q
  | 0, .leaf _ => rfl
  | q + 1, .query _ lo hi => by
    simp only [QueryTree.leaves, List.length_append, lo.leaves_length, hi.leaves_length,
               Nat.pow_succ, Nat.mul_two]

theorem QueryTree.run_mem_leaves {n : Nat} : ∀ {q : Nat} (T : QueryTree n q) (s : Fin n → Bool),
    T.run s ∈ T.leaves
  | 0, .leaf ans, _ => List.mem_cons_self
  | _ + 1, .query x lo hi, s => by
    simp only [QueryTree.run, QueryTree.leaves, List.mem_append]
    cases bvOracle n s x
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact Or.inl (lo.run_mem_leaves s)
    · simp only [↓reduceIte]; exact Or.inr (hi.run_mem_leaves s)

/-- Enumeration of all `2^n` Boolean vectors in `{0, 1}^n` with `Nodup`. -/
def allBits : (n : Nat) → List (Fin n → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 =>
    (allBits n).map (fun x => Fin.cases false x) ++
    (allBits n).map (fun x => Fin.cases true x)

theorem allBits_length (n : Nat) : (allBits n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [allBits, List.length_append, List.length_map, ih, Nat.pow_succ, Nat.mul_two]

theorem allBits_nodup (n : Nat) : (allBits n).Nodup := by
  induction n with
  | zero => simp [allBits]
  | succ k ih =>
    simp only [allBits]
    have hinj : ∀ (b : Bool), ∀ x y : Fin k → Bool,
        (Fin.cases b x : Fin (k + 1) → Bool) = Fin.cases b y → x = y := by
      intro b x y h; funext i; exact congrFun h i.succ
    have hmap_nd : ∀ (b : Bool) (l : List (Fin k → Bool)), l.Nodup →
        (l.map (fun x => (Fin.cases b x : Fin (k + 1) → Bool))).Nodup := by
      intro b l; induction l with
      | nil => intro _; exact List.nodup_nil
      | cons a rest ihr =>
        intro hnd; rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ihr hnd.2⟩
        intro hm; rw [List.mem_map] at hm
        obtain ⟨y, hy, heq⟩ := hm
        have := hinj b y a heq; subst this; exact hnd.1 hy
    rw [List.nodup_append]
    refine ⟨hmap_nd false _ ih, hmap_nd true _ ih, ?_⟩
    intro u hu v hv huv
    rw [List.mem_map] at hu hv
    obtain ⟨x, _, rfl⟩ := hu
    obtain ⟨y, _, rfl⟩ := hv
    have h0 := congrFun huv 0
    simp at h0

theorem allBits_mem (n : Nat) (s : Fin n → Bool) : s ∈ allBits n := by
  induction n with
  | zero =>
    have h : s = (fun i => Fin.elim0 i) := by funext i; exact Fin.elim0 i
    simp [allBits, h]
  | succ k ih =>
    simp only [allBits, List.mem_append, List.mem_map]
    have heta : Fin.cases (s 0) (fun i => s i.succ) = s := by
      funext i; refine Fin.cases rfl (fun _ => rfl) i
    cases hs0 : s 0 with
    | false =>
      refine Or.inl ⟨fun i => s i.succ, ih _, ?_⟩
      rw [← hs0, heta]
    | true =>
      refine Or.inr ⟨fun i => s i.succ, ih _, ?_⟩
      rw [← hs0, heta]

/-- **Bernstein–Vazirani Classical Query Lower Bound (`D_Q(BV_n) ≥ n`)**:
    No deterministic classical decision tree of depth `q < n` can correctly
    recover every hidden string `s ∈ {0, 1}^n` (`∃ s, T.run s ≠ s`). -/
theorem bv_classical_query_lower_bound {n q : Nat} (hq : q < n) (T : QueryTree n q) :
    ∃ s : Fin n → Bool, T.run s ≠ s := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ s : Fin n → Bool, T.run s = s := by
    intro s
    apply Classical.byContradiction
    intro hne; exact hno ⟨s, hne⟩
  have hsub : ∀ s ∈ allBits n, s ∈ T.leaves := by
    intro s _
    rw [← hall s]
    exact T.run_mem_leaves s
  have hle : ∀ (l₁ l₂ : List (Fin n → Bool)), l₁.Nodup → (∀ z ∈ l₁, z ∈ l₂) → l₁.length ≤ l₂.length := by
    intro l₁; induction l₁ with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a t ih =>
      intro l₂ hnd1 hs1; rw [List.nodup_cons] at hnd1
      obtain ⟨p, r, rfl⟩ := List.append_of_mem (hs1 a List.mem_cons_self)
      have hsub' : ∀ z ∈ t, z ∈ p ++ r := by
        intro z hz
        have hm := hs1 z (List.mem_cons_of_mem a hz)
        simp only [List.mem_append, List.mem_cons] at hm ⊢
        rcases hm with hp | rfl | hr
        · exact Or.inl hp
        · exact absurd hz hnd1.1
        · exact Or.inr hr
      have := ih (p ++ r) hnd1.2 hsub'
      simp only [List.length_cons, List.length_append] at this ⊢; omega
  have hbad := hle (allBits n) T.leaves (allBits_nodup n) hsub
  rw [allBits_length, T.leaves_length] at hbad
  have hpow : 2 ^ q < 2 ^ n := by
    have hmono : ∀ a b : Nat, a < b → 2 ^ a < 2 ^ b := by
      intro a b hab
      induction hab with
      | refl =>
        have hpos : 0 < 2 ^ a := Nat.pow_pos (by decide)
        rw [Nat.pow_succ, Nat.mul_two]; omega
      | @step m _ ih =>
        have hpos : 0 < 2 ^ m := Nat.pow_pos (by decide)
        rw [Nat.pow_succ, Nat.mul_two]; omega
    exact hmono q n hq
  omega

#print axioms bv_quantum_one_query
#print axioms bv_classical_query_lower_bound

end ComplexityTheory.BernsteinVazirani
