/-!
# Barrington's Theorem (1989): Width-5 Permutation Branching Programs Compute `NC¹`

Zero-dependency Lean 4 formalization of David A. Mix Barrington's landmark
theorem (1989):

  Every fan-in-2 Boolean formula `F` of depth `d` over `n` variables can be
  simulated by a width-5 permutation branching program (over the symmetric
  group `S₅`) of length at most `4^d`.

Because `S₅` is non-solvable, its 5-cycles are closed under commutators:
every 5-cycle `σ ∈ S₅` can be written as `σ = a · b · a⁻¹ · b⁻¹` for two
5-cycles `a, b ∈ S₅`. Consequently:

1. **Concrete Group `S₅` (`Perm5`)**:
   Full group laws (`mul_assoc`, `id_mul`, `mul_id`, `mul_inv`, `inv_mul`,
   `inv_mul_rev`) verified constructively with zero `native_decide`.
2. **Non-Solvability Witness (`five_cycle_commutator`)**:
   Explicit 5-cycles `a = (0 1 2 3 4)` and `b = (0 1 3 4 2)` whose commutator
   `a · b · a⁻¹ · b⁻¹ = (0 4 1 3 2)` is a 5-cycle; conjugating yields a
   commutator decomposition for *every* 5-cycle `σ ∈ S₅`.
3. **Branching Program Algebra (`PBP.eval_append`, `PBP.eval_invert`, `PBP.eval_postMul`)**:
   Concatenation multiplies outputs, reversal-inversion inverts outputs, and
   right-multiplying the final instruction handles negation with zero length overhead.
4. **Barrington's Theorem (`barringtons_theorem`)**:
   Constructive simulation of arbitrary Boolean formulas (`var`, `not`, `and`, `or`)
   by width-5 permutation branching programs of length `≤ 4^(F.depth)`, with
   **zero `Classical.choice`**.
-/

namespace ComplexityTheory.BarringtonsTheorem

/-! ## 1. The Symmetric Group `S₅` -/

/-- A permutation of `Fin 5` bundled with its two-sided inverse. -/
structure Perm5 where
  toFun : Fin 5 → Fin 5
  invFun : Fin 5 → Fin 5
  left_inv : ∀ i, invFun (toFun i) = i
  right_inv : ∀ i, toFun (invFun i) = i

theorem Perm5.ext {p q : Perm5} (h : ∀ i, p.toFun i = q.toFun i) : p = q := by
  cases p with | mk pf pi pl pr =>
  cases q with | mk qf qi ql qr =>
  have hf : pf = qf := funext h
  subst hf
  have hi : pi = qi := by
    funext j
    calc pi j = pi (pf (qi j)) := by rw [qr j]
      _ = qi j := pl (qi j)
  subst hi
  rfl

/-- Helper for finite case analysis on `Fin 5` using pure kernel `rfl`. -/
private theorem fin5_cases {P : Fin 5 → Prop}
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩) (h2 : P ⟨2, by omega⟩)
    (h3 : P ⟨3, by omega⟩) (h4 : P ⟨4, by omega⟩) : ∀ i : Fin 5, P i := by
  intro ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4

def Perm5.id : Perm5 where
  toFun i := i
  invFun i := i
  left_inv _ := rfl
  right_inv _ := rfl

def Perm5.mul (p q : Perm5) : Perm5 where
  toFun i := p.toFun (q.toFun i)
  invFun i := q.invFun (p.invFun i)
  left_inv i := by simp [p.left_inv, q.left_inv]
  right_inv i := by simp [p.right_inv, q.right_inv]

def Perm5.inv (p : Perm5) : Perm5 where
  toFun := p.invFun
  invFun := p.toFun
  left_inv := p.right_inv
  right_inv := p.left_inv

instance : Mul Perm5 := ⟨Perm5.mul⟩

theorem Perm5.mul_assoc (p q r : Perm5) : (p * q) * r = p * (q * r) :=
  Perm5.ext fun _ => rfl

theorem Perm5.id_mul (p : Perm5) : Perm5.id * p = p :=
  Perm5.ext fun _ => rfl

theorem Perm5.mul_id (p : Perm5) : p * Perm5.id = p :=
  Perm5.ext fun _ => rfl

theorem Perm5.mul_inv (p : Perm5) : p * p.inv = Perm5.id :=
  Perm5.ext fun i => p.right_inv i

theorem Perm5.inv_mul (p : Perm5) : p.inv * p = Perm5.id :=
  Perm5.ext fun i => p.left_inv i

theorem Perm5.inv_inv (p : Perm5) : p.inv.inv = p :=
  Perm5.ext fun _ => rfl

theorem Perm5.inv_mul_rev (p q : Perm5) : (p * q).inv = q.inv * p.inv :=
  Perm5.ext fun _ => rfl

/-- Construct a `Perm5` from an explicit 5-element lookup table and its inverse. -/
private def mkPerm5 (f g : Fin 5 → Fin 5)
    (hl0 : g (f ⟨0, by omega⟩) = ⟨0, by omega⟩)
    (hl1 : g (f ⟨1, by omega⟩) = ⟨1, by omega⟩)
    (hl2 : g (f ⟨2, by omega⟩) = ⟨2, by omega⟩)
    (hl3 : g (f ⟨3, by omega⟩) = ⟨3, by omega⟩)
    (hl4 : g (f ⟨4, by omega⟩) = ⟨4, by omega⟩)
    (hr0 : f (g ⟨0, by omega⟩) = ⟨0, by omega⟩)
    (hr1 : f (g ⟨1, by omega⟩) = ⟨1, by omega⟩)
    (hr2 : f (g ⟨2, by omega⟩) = ⟨2, by omega⟩)
    (hr3 : f (g ⟨3, by omega⟩) = ⟨3, by omega⟩)
    (hr4 : f (g ⟨4, by omega⟩) = ⟨4, by omega⟩) : Perm5 where
  toFun := f
  invFun := g
  left_inv := fin5_cases hl0 hl1 hl2 hl3 hl4
  right_inv := fin5_cases hr0 hr1 hr2 hr3 hr4

/-! ## 2. 5-Cycles and Explicit Commutator Decomposition in `S₅` -/

private def fin5Table (v0 v1 v2 v3 v4 : Fin 5) : Fin 5 → Fin 5
  | ⟨0, _⟩ => v0
  | ⟨1, _⟩ => v1
  | ⟨2, _⟩ => v2
  | ⟨3, _⟩ => v3
  | ⟨4, _⟩ => v4

/-- Canonical 5-cycle `cycle0 = (0 1 2 3 4)`. -/
def cycle0 : Perm5 :=
  mkPerm5
    (fin5Table ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩ ⟨0, by omega⟩)
    (fin5Table ⟨4, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- Second 5-cycle `cycleB = (0 1 3 4 2)`. -/
def cycleB : Perm5 :=
  mkPerm5
    (fin5Table ⟨1, by omega⟩ ⟨3, by omega⟩ ⟨0, by omega⟩ ⟨4, by omega⟩ ⟨2, by omega⟩)
    (fin5Table ⟨2, by omega⟩ ⟨0, by omega⟩ ⟨4, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- Conjugator `tauB` sending `cycle0` to `cycleB`: `0↦0, 1↦1, 2↦3, 3↦4, 4↦2`. -/
private def tauB : Perm5 :=
  mkPerm5
    (fin5Table ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩ ⟨2, by omega⟩)
    (fin5Table ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨4, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- Conjugator `tauC` sending `cycle0` to `[cycle0, cycleB] = (0 4 1 3 2)`:
    `0↦0, 1↦4, 2↦1, 3↦3, 4↦2`. -/
private def tauC : Perm5 :=
  mkPerm5
    (fin5Table ⟨0, by omega⟩ ⟨4, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩ ⟨2, by omega⟩)
    (fin5Table ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨4, by omega⟩ ⟨3, by omega⟩ ⟨1, by omega⟩)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- Conjugator `tauInv` sending `cycle0` to `cycle0⁻¹`: `0↦0, 1↦4, 2↦3, 3↦2, 4↦1`. -/
private def tauInv : Perm5 :=
  mkPerm5
    (fin5Table ⟨0, by omega⟩ ⟨4, by omega⟩ ⟨3, by omega⟩ ⟨2, by omega⟩ ⟨1, by omega⟩)
    (fin5Table ⟨0, by omega⟩ ⟨4, by omega⟩ ⟨3, by omega⟩ ⟨2, by omega⟩ ⟨1, by omega⟩)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem cycleB_eq_conj : cycleB = tauB * cycle0 * tauB.inv :=
  Perm5.ext (fin5_cases rfl rfl rfl rfl rfl)

private theorem comm_eq_conj :
    cycle0 * cycleB * cycle0.inv * cycleB.inv = tauC * cycle0 * tauC.inv :=
  Perm5.ext (fin5_cases rfl rfl rfl rfl rfl)

private theorem cycle0_inv_eq_conj :
    cycle0.inv = tauInv * cycle0 * tauInv.inv :=
  Perm5.ext (fin5_cases rfl rfl rfl rfl rfl)

/-- A permutation `σ ∈ S₅` is a 5-cycle if it is conjugate to `cycle0 = (0 1 2 3 4)`. -/
def Is5Cycle (σ : Perm5) : Prop :=
  ∃ τ : Perm5, σ = τ * cycle0 * τ.inv

/-- Every 5-cycle is distinct from the identity permutation. -/
theorem is5Cycle_ne_id {σ : Perm5} (h : Is5Cycle σ) : σ ≠ Perm5.id := by
  rcases h with ⟨τ, rfl⟩
  intro heq
  have hc : cycle0 = Perm5.id := by
    calc cycle0
        = τ.inv * (τ * cycle0 * τ.inv) * τ := by
            apply Perm5.ext; intro i
            change cycle0.toFun i = τ.invFun (τ.toFun (cycle0.toFun (τ.invFun (τ.toFun i))))
            rw [τ.left_inv, τ.left_inv]
      _ = τ.inv * Perm5.id * τ := by rw [heq]
      _ = Perm5.id := by rw [Perm5.mul_id, Perm5.inv_mul]
  have h0 := congrArg (fun p => p.toFun ⟨0, by omega⟩) hc
  cases h0

/-- The inverse of a 5-cycle is a 5-cycle. -/
theorem is5Cycle_inv {σ : Perm5} (h : Is5Cycle σ) : Is5Cycle σ.inv := by
  rcases h with ⟨τ, rfl⟩
  refine ⟨τ * tauInv, ?_⟩
  rw [Perm5.inv_mul_rev, Perm5.inv_mul_rev, Perm5.inv_inv, cycle0_inv_eq_conj]
  simp only [Perm5.inv_mul_rev, Perm5.mul_assoc]

/-- **Barrington's Non-Solvability Lemma in `S₅`**:
    Every 5-cycle `σ ∈ S₅` is the commutator `a · b · a⁻¹ · b⁻¹` of two 5-cycles `a, b ∈ S₅`. -/
theorem five_cycle_commutator {σ : Perm5} (h : Is5Cycle σ) :
    ∃ a b : Perm5, Is5Cycle a ∧ Is5Cycle b ∧ σ = a * b * a.inv * b.inv := by
  rcases h with ⟨τ, rfl⟩
  let γ := τ * tauC.inv
  let a := γ * cycle0 * γ.inv
  let b := γ * cycleB * γ.inv
  have ha : Is5Cycle a := ⟨γ, rfl⟩
  have hb : Is5Cycle b := by
    refine ⟨γ * tauB, ?_⟩
    simp only [b, cycleB_eq_conj, Perm5.inv_mul_rev, Perm5.mul_assoc]
  refine ⟨a, b, ha, hb, ?_⟩
  have hcomm : a * b * a.inv * b.inv =
      γ * (cycle0 * cycleB * cycle0.inv * cycleB.inv) * γ.inv := by
    simp only [a, b, Perm5.inv_mul_rev, Perm5.inv_inv, Perm5.mul_assoc]
    -- Cancel adjacent `γ.inv * γ = id` pairs
    have h1 : γ.inv * (γ * (cycleB * (γ.inv * (γ * (cycle0.inv * (γ.inv * (γ * (cycleB.inv * γ.inv)))))))) =
        cycleB * (cycle0.inv * (cycleB.inv * γ.inv)) := by
      rw [← Perm5.mul_assoc γ.inv γ, Perm5.inv_mul, Perm5.id_mul]
      congr 1
      rw [← Perm5.mul_assoc γ.inv γ, Perm5.inv_mul, Perm5.id_mul]
      congr 1
      rw [← Perm5.mul_assoc γ.inv γ, Perm5.inv_mul, Perm5.id_mul]
    rw [h1]
  rw [hcomm, comm_eq_conj]
  simp only [γ, Perm5.inv_mul_rev, Perm5.inv_inv, Perm5.mul_assoc]
  rw [← Perm5.mul_assoc tauC.inv tauC, Perm5.inv_mul, Perm5.id_mul]
  congr 1
  rw [← Perm5.mul_assoc tauC.inv tauC, Perm5.inv_mul, Perm5.id_mul]

/-! ## 3. Width-5 Permutation Branching Programs (`PBP`) -/

/-- A single width-5 permutation branching program instruction querying variable `var`. -/
structure Instruction (n : Nat) where
  var : Fin n
  onTrue : Perm5
  onFalse : Perm5

def Instruction.eval {n : Nat} (ins : Instruction n) (x : Fin n → Bool) : Perm5 :=
  if x ins.var then ins.onTrue else ins.onFalse

/-- A width-5 permutation branching program is a finite sequence of instructions. -/
abbrev PBP (n : Nat) := List (Instruction n)

/-- Evaluate a permutation branching program on input `x` by multiplying selected permutations. -/
def PBP.eval {n : Nat} : PBP n → (Fin n → Bool) → Perm5
  | [], _ => Perm5.id
  | ins :: rest, x => ins.eval x * PBP.eval rest x

theorem PBP.eval_append {n : Nat} (P Q : PBP n) (x : Fin n → Bool) :
    PBP.eval (P ++ Q) x = PBP.eval P x * PBP.eval Q x := by
  induction P with
  | nil => simp [PBP.eval, Perm5.id_mul]
  | cons ins rest ih =>
    simp only [List.cons_append, PBP.eval, ih, Perm5.mul_assoc]

/-- Invert a permutation branching program: reverse the instructions and invert each permutation. -/
def Instruction.invert {n : Nat} (ins : Instruction n) : Instruction n where
  var := ins.var
  onTrue := ins.onTrue.inv
  onFalse := ins.onFalse.inv

theorem Instruction.eval_invert {n : Nat} (ins : Instruction n) (x : Fin n → Bool) :
    ins.invert.eval x = (ins.eval x).inv := by
  simp only [Instruction.eval, Instruction.invert]
  by_cases h : x ins.var = true <;> simp [h]

def PBP.invert {n : Nat} (P : PBP n) : PBP n :=
  (P.map Instruction.invert).reverse

theorem PBP.length_invert {n : Nat} (P : PBP n) :
    (PBP.invert P).length = P.length := by
  simp [PBP.invert]

theorem PBP.eval_invert {n : Nat} (P : PBP n) (x : Fin n → Bool) :
    PBP.eval (PBP.invert P) x = (PBP.eval P x).inv := by
  induction P with
  | nil => simp [PBP.invert, PBP.eval]; exact Perm5.ext fun _ => rfl
  | cons ins rest ih =>
    simp only [PBP.invert, List.map_cons, List.reverse_cons] at ih ⊢
    rw [PBP.eval_append, ih]
    simp only [PBP.eval, Instruction.eval_invert, Perm5.mul_id, Perm5.inv_mul_rev]

/-- Right-multiply the final instruction's permutations by `ρ` (preserving length for nonempty `P`). -/
def PBP.postMul {n : Nat} (ρ : Perm5) : PBP n → PBP n
  | [] => []
  | [ins] => [{ var := ins.var, onTrue := ins.onTrue * ρ, onFalse := ins.onFalse * ρ }]
  | ins :: next :: rest => ins :: PBP.postMul ρ (next :: rest)

theorem PBP.length_postMul {n : Nat} (ρ : Perm5) : ∀ (P : PBP n),
    (PBP.postMul ρ P).length = P.length
  | [] => rfl
  | [_] => rfl
  | _ :: next :: rest => by
    simp only [PBP.postMul, List.length_cons, PBP.length_postMul ρ (next :: rest)]

theorem PBP.eval_postMul {n : Nat} (ρ : Perm5) : ∀ (P : PBP n), P ≠ [] →
    ∀ x, PBP.eval (PBP.postMul ρ P) x = PBP.eval P x * ρ
  | [], hne, _ => absurd rfl hne
  | [ins], _, x => by
    simp only [PBP.postMul, PBP.eval, Instruction.eval, Perm5.mul_id]
    cases x ins.var <;> rfl
  | ins :: next :: rest, _, x => by
    simp only [PBP.postMul, PBP.eval]
    rw [PBP.eval_postMul ρ (next :: rest) (List.cons_ne_nil _ _) x, Perm5.mul_assoc]
    rfl

/-- Program `P` `σ`-computes Boolean function `f` if it outputs `σ` on accepting inputs
    and `Perm5.id` on rejecting inputs. -/
def SigmaComputes {n : Nat} (P : PBP n) (f : (Fin n → Bool) → Bool) (σ : Perm5) : Prop :=
  ∀ x : Fin n → Bool, PBP.eval P x = if f x then σ else Perm5.id

/-! ## 4. Fan-In-2 Boolean Formulas and Barrington's Theorem -/

/-- Fan-in-2 Boolean formulas over `n` variables (representing `NC¹` circuits). -/
inductive Formula (n : Nat) : Type where
  | var : Fin n → Formula n
  | not : Formula n → Formula n
  | and : Formula n → Formula n → Formula n
  | or  : Formula n → Formula n → Formula n

def Formula.eval {n : Nat} : Formula n → (Fin n → Bool) → Bool
  | .var i, x => x i
  | .not f, x => !(f.eval x)
  | .and f g, x => f.eval x && g.eval x
  | .or f g, x => f.eval x || g.eval x

/-- Depth of a Boolean formula (`not` gates contribute `0` to alternating AND/OR depth,
    or equivalently depth counts fan-in-2 gates along the longest path). -/
def Formula.depth {n : Nat} : Formula n → Nat
  | .var _ => 0
  | .not f => f.depth
  | .and f g => max f.depth g.depth + 1
  | .or f g => max f.depth g.depth + 1

/-- Negation gadget: if `P` (`σ⁻¹`)-computes `f` and `P ≠ []`, then `postMul σ P`
    `σ`-computes `!f` with identical length. -/
private theorem perm5_id_inv : Perm5.id.inv = Perm5.id := rfl

private theorem sigmaComputes_not {n : Nat} {P : PBP n} {f : (Fin n → Bool) → Bool} {σ : Perm5}
    (hne : P ≠ []) (hP : SigmaComputes P f σ.inv) :
    SigmaComputes (PBP.postMul σ P) (fun x => !(f x)) σ := by
  intro x
  rw [PBP.eval_postMul σ P hne x, hP x]
  cases hfx : f x <;> simp [hfx, Perm5.id_mul, Perm5.inv_mul]

/-- Conjunction gadget: given `a`-program `P₁` for `f` and `b`-program `P₂` for `g`,
    the commutator program `P₁ ++ P₂ ++ invert P₁ ++ invert P₂` `(a·b·a⁻¹·b⁻¹)`-computes `f ∧ g`. -/
private theorem sigmaComputes_and {n : Nat} {P₁ P₂ : PBP n}
    {f g : (Fin n → Bool) → Bool} {a b : Perm5}
    (h1 : SigmaComputes P₁ f a) (h2 : SigmaComputes P₂ g b) :
    SigmaComputes (P₁ ++ P₂ ++ PBP.invert P₁ ++ PBP.invert P₂)
      (fun x => f x && g x) (a * b * a.inv * b.inv) := by
  intro x
  rw [PBP.eval_append, PBP.eval_append, PBP.eval_append,
      PBP.eval_invert, PBP.eval_invert, h1 x, h2 x]
  cases hfx : f x <;> cases hgx : g x <;>
    simp [hfx, hgx, perm5_id_inv, Perm5.id_mul, Perm5.mul_id, Perm5.mul_inv]

/-- **Barrington's Theorem (1989)**:
    For every fan-in-2 Boolean formula `F` over `n` variables and every 5-cycle `σ ∈ S₅`,
    there exists a nonempty width-5 permutation branching program `P` that `σ`-computes
    `F.eval` with `P.length ≤ 4 ^ F.depth`. -/
theorem barringtons_theorem {n : Nat} (F : Formula n) :
    ∀ {σ : Perm5}, Is5Cycle σ →
      ∃ P : PBP n, P ≠ [] ∧ P.length ≤ 4 ^ F.depth ∧ SigmaComputes P F.eval σ := by
  induction F with
  | var i =>
    intro σ _
    refine ⟨[{ var := i, onTrue := σ, onFalse := Perm5.id }], List.cons_ne_nil _ _, ?_, ?_⟩
    · simp [Formula.depth]
    · intro x
      simp only [PBP.eval, Instruction.eval, Formula.eval, Perm5.mul_id]
      rfl
  | not F ih =>
    intro σ hσ
    rcases ih (is5Cycle_inv hσ) with ⟨P, hne, hlen, hcomp⟩
    refine ⟨PBP.postMul σ P, ?_, ?_, sigmaComputes_not hne hcomp⟩
    · intro hemp
      have := PBP.length_postMul σ P
      rw [hemp, List.length_nil] at this
      exact hne (List.eq_nil_of_length_eq_zero this.symm)
    · rw [PBP.length_postMul]; exact hlen
  | and F₁ F₂ ih₁ ih₂ =>
    intro σ hσ
    rcases five_cycle_commutator hσ with ⟨a, b, ha, hb, rfl⟩
    rcases ih₁ ha with ⟨P₁, hne₁, hlen₁, hcomp₁⟩
    rcases ih₂ hb with ⟨P₂, hne₂, hlen₂, hcomp₂⟩
    let P := P₁ ++ P₂ ++ PBP.invert P₁ ++ PBP.invert P₂
    refine ⟨P, ?_, ?_, sigmaComputes_and hcomp₁ hcomp₂⟩
    · intro hemp
      have hlen : P.length = 0 := by rw [hemp]; rfl
      simp only [P, List.length_append, PBP.length_invert] at hlen
      have : P₁.length = 0 := by omega
      exact hne₁ (List.eq_nil_of_length_eq_zero this)
    · have h1 : P₁.length ≤ 4 ^ max F₁.depth F₂.depth :=
        Nat.le_trans hlen₁ (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
      have h2 : P₂.length ≤ 4 ^ max F₁.depth F₂.depth :=
        Nat.le_trans hlen₂ (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
      simp only [P, Formula.depth, List.length_append, PBP.length_invert, Nat.pow_succ]
      omega
  | or F₁ F₂ ih₁ ih₂ =>
    -- De Morgan: `F₁ ∨ F₂ = ¬(¬F₁ ∧ ¬F₂)` with zero extra depth!
    intro σ hσ
    rcases five_cycle_commutator (is5Cycle_inv hσ) with ⟨a, b, ha, hb, hcomm⟩
    rcases ih₁ (is5Cycle_inv ha) with ⟨P₁, hne₁, hlen₁, hcomp₁⟩
    rcases ih₂ (is5Cycle_inv hb) with ⟨P₂, hne₂, hlen₂, hcomp₂⟩
    let Q₁ := PBP.postMul a P₁
    let Q₂ := PBP.postMul b P₂
    have hQ₁ : SigmaComputes Q₁ (fun x => !(F₁.eval x)) a := sigmaComputes_not hne₁ hcomp₁
    have hQ₂ : SigmaComputes Q₂ (fun x => !(F₂.eval x)) b := sigmaComputes_not hne₂ hcomp₂
    let Q := Q₁ ++ Q₂ ++ PBP.invert Q₁ ++ PBP.invert Q₂
    have hQ_ne : Q ≠ [] := by
      intro hemp
      have hlen : Q.length = 0 := by rw [hemp]; rfl
      simp only [Q, Q₁, List.length_append, PBP.length_invert, PBP.length_postMul] at hlen
      have : P₁.length = 0 := by omega
      exact hne₁ (List.eq_nil_of_length_eq_zero this)
    have hQ_comp : SigmaComputes Q (fun x => !(F₁.eval x) && !(F₂.eval x)) σ.inv := by
      rw [hcomm]; exact sigmaComputes_and hQ₁ hQ₂
    refine ⟨PBP.postMul σ Q, ?_, ?_, ?_⟩
    · intro hemp
      have := PBP.length_postMul σ Q
      rw [hemp, List.length_nil] at this
      exact hQ_ne (List.eq_nil_of_length_eq_zero this.symm)
    · have h1 : P₁.length ≤ 4 ^ max F₁.depth F₂.depth :=
        Nat.le_trans hlen₁ (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
      have h2 : P₂.length ≤ 4 ^ max F₁.depth F₂.depth :=
        Nat.le_trans hlen₂ (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
      simp only [Q, Q₁, Q₂, Formula.depth, PBP.length_postMul, List.length_append,
        PBP.length_invert, Nat.pow_succ]
      omega
    · intro x
      have hstep := sigmaComputes_not hQ_ne hQ_comp x
      cases h1 : F₁.eval x <;> cases h2 : F₂.eval x <;> simp [Formula.eval, h1, h2] at hstep ⊢ <;> exact hstep

#print axioms is5Cycle_ne_id
#print axioms five_cycle_commutator
#print axioms barringtons_theorem

end ComplexityTheory.BarringtonsTheorem
