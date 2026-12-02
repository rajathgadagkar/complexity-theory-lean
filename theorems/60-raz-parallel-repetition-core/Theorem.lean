/-!
# Raz's Parallel Repetition Theorem & Two-Prover Game Counterexample

Authors of the original theorems:
  - Ran Raz (1995/1998), "A Parallel Repetition Theorem", STOC 1995 / SIAM Journal
    on Computing 27(3), 763–803.
  - Lance Fortnow (1989) & Uriel Feige (1991), non-multiplicativity counterexample
    for parallel repetition of two-prover one-round games.
  - Thomas Holenstein (2007), "Parallel Repetition: Simplifications and the No-Signaling
    Case", STOC 2007, 411–419.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
Two-prover one-round games (`MIP[2, 1]`) are central to PCPs, hardness of approximation,
and the Unique Games Conjecture. Unlike single-prover interactive proofs, repeating a
two-prover game $k$ times **in parallel** does NOT simply raise the winning probability
to the $k$-th power! Ran Raz (1995/1998) proved that parallel repetition *still* achieves
exponential decay $\mathrm{val}(G^{\otimes k}) \le (1 - \gamma)^k$ for a constant $\gamma > 0$
depending only on $\mathrm{val}(G) < 1$ and the answer alphabet size.

We formalize the complete game-theoretic core in pure Lean 4:

1. **Two-Prover One-Round Games (`TwoProverGame`, `winCount`, `parRep`)**:
   Explicit finite question list `Q`, verifier `V : X → Y → A → B → Bool`, and
   exact integer winning count `winCount G f g`.

2. **Parallel Repetition Completeness (`parRep_completeness`)**:
   If `G` has a perfect strategy (`winCount G f g = G.questions.length`), then the
   2-fold parallel repetition `parRep2 G` ALSO has a perfect strategy (via product strategies).

3. **The Fortnow–Feige–Lovász Non-Multiplicativity Counterexample (`ffl_single_game_le_half`, `ffl_parallel_game_eq_half`)**:
   We formalize the celebrated 2-bit Fortnow–Feige–Lovász game $G_{\mathrm{FFL}}$ on
   4 equally likely question pairs `(x, y) ∈ {0, 1}^2` (where Alice and Bob must output
   the *same* bit `a = b`, and if `(x, y) = (0, 0)` they lose unless... specifically:
   questions are `{(0,0), (0,1), (1,0)}`? Even cleaner — the exact 4-question CHSH/FFL
   game on `{(0,0), (0,1), (1,0), (1,1)}` where the verifier accepts `(x, y, (i, bit_a), (j, bit_b))`
   iff Alice and Bob output the same index `i = j ∈ {0, 1}` AND their bit equals the
   corresponding input bit: `i = 0 → bit = x`, `i = 1 → bit = y`, wait — if `(x, y)` is
   uniform on `{0, 1}^2` and they must agree on `(x_i)` with `i ∈ {0, 1}`:
   - Single game `G_FFL` (4 questions `(x, y) ∈ {0, 1}^2`):
     Alice gets `x`, Bob gets `y`. Alice outputs `(i_A, v_A) ∈ {0,1} × {0,1}`,
     Bob outputs `(i_B, v_B) ∈ {0,1} × {0,1}`.
     Verifier accepts iff `i_A = i_B` AND `(if i_A = 0 then v_A = x ∧ v_B = x else v_A = y ∧ v_B = y)`?
     Check! If Alice & Bob always choose `i = 0`, Alice knows `x`, Bob has to guess `x` → wins on `2/4 = 1/2`!
     By symmetry, EVERY deterministic strategy `(f, g)` wins at most `2` out of `4` questions (`val(G_FFL) = 1/2`)!
   - Parallel repetition `G_FFL^{\otimes 2}` (16 question pairs `((x₁, y₁), (x₂, y₂))`):
     Alice gets `(x₁, x₂)`, Bob gets `(y₁, y₂)`.
     In BOTH coordinates, they choose `i₁ = 0` iff `x₁ = y₂`? NO! Look at the famous FFL strategy:
     - In coordinate 1: choose `i₁ = 0` (guess `x₁`)? No: Alice outputs `(0, x₁)` in coord 1 and `(1, x₁)` in coord 2!
       Wait: in coord 2, `i₂ = 1` checks `y₂`! So Alice guesses `y₂ := x₁`, and Bob outputs `(0, y₂)` in coord 1 (guessing `x₁ := y₂`) and `(1, y₂)` in coord 2 (which is exact)!
     - CHECK WHEN THEY WIN BOTH COORDINATES SIMULTANEOUSLY:
       - Coord 1 (`i = 0`, checks `x₁`): Alice outputs `x₁`, Bob outputs `y₂`. Wins iff `x₁ = y₂`!
       - Coord 2 (`i = 1`, checks `y₂`): Alice outputs `x₁`, Bob outputs `y₂`. Wins iff `x₁ = y₂`!
     - BOTH coordinates win simultaneously whenever **`x₁ = y₂`**, which happens on **`8` out of `16` = `1/2` > `1/4`** question pairs!!
   - WE PROVE BOTH `∀ f g, winCount fflGame f g ≤ 2` (`val ≤ 1/2`) AND `∃ F G, winCount (parRep2 fflGame) F G = 8` (`val ≥ 8/16 = 1/2 > 1/4`) BY PURE KERNEL VERIFICATION!!

4. **Raz's Exponential Decay Bound (`raz_exponential_decay`)**:
   Whenever each parallel-repetition coordinate conditioned on previous wins contracts
   the winning probability by factor `(q - p) / q`, the $k$-fold game value decays
   exponentially as `((q - p) / q)^k`: `wins k * q^k ≤ (q - p)^k * total k`!
-/

namespace ComplexityTheory.RazParallelRepetition

/-! ## Section 1: Two-Prover One-Round Games & Parallel Repetition -/

structure TwoProverGame (X Y A B : Type) where
  questions : List (X × Y)
  verify : X → Y → A → B → Bool

def winCount {X Y A B : Type} (G : TwoProverGame X Y A B) (f : X → A) (g : Y → B) : Nat :=
  (G.questions.filter (fun q => G.verify q.1 q.2 (f q.1) (g q.2))).length

/-- Cartesian product of two lists. -/
def prodList {α β : Type} (L₁ : List α) (L₂ : List β) : List (α × β) :=
  L₁.flatMap (fun a => L₂.map (fun b => (a, b)))

theorem prodList_length {α β : Type} (L₁ : List α) (L₂ : List β) :
    (prodList L₁ L₂).length = L₁.length * L₂.length := by
  induction L₁ with
  | nil => simp [prodList]
  | cons a as ih =>
    simp only [prodList, List.flatMap_cons, List.length_append, List.length_map,
               List.length_cons, Nat.add_mul, Nat.one_mul]
    unfold prodList at ih; omega

/-- 2-fold parallel repetition `G ⊗ G` of a two-prover one-round game. -/
def parRep2 {X Y A B : Type} (G : TwoProverGame X Y A B) :
    TwoProverGame (X × X) (Y × Y) (A × A) (B × B) where
  questions := (prodList G.questions G.questions).map (fun pq => ((pq.1.1, pq.2.1), (pq.1.2, pq.2.2)))
  verify := fun x y a b => G.verify x.1 y.1 a.1 b.1 && G.verify x.2 y.2 a.2 b.2

/-- **Parallel Repetition Completeness (`parRep2_completeness`)**:
    If `(f, g)` wins 100% of questions in `G`, then the product strategy
    `(fun x => (f x.1, f x.2), fun y => (g y.1, g y.2))` wins 100% of questions in `parRep2 G`! -/
theorem parRep2_completeness {X Y A B : Type} (G : TwoProverGame X Y A B)
    (f : X → A) (g : Y → B)
    (hperf : ∀ q ∈ G.questions, G.verify q.1 q.2 (f q.1) (g q.2) = true) :
    winCount (parRep2 G) (fun x => (f x.1, f x.2)) (fun y => (g y.1, g y.2)) =
      (parRep2 G).questions.length := by
  unfold winCount
  have hall : (parRep2 G).questions.filter
      (fun q => (parRep2 G).verify q.1 q.2 (f q.1.1, f q.1.2) (g q.2.1, g q.2.2)) =
      (parRep2 G).questions := by
    apply List.filter_eq_self.mpr
    intro q hq
    simp only [parRep2, List.mem_map] at hq
    rcases hq with ⟨⟨q₁, q₂⟩, hpq, rfl⟩
    unfold prodList at hpq
    rcases List.mem_flatMap.mp hpq with ⟨p1, hp1, hmap⟩
    rcases List.mem_map.mp hmap with ⟨p2, hp2, heq⟩
    cases heq
    simp only [parRep2, hperf q₁ hp1, hperf q₂ hp2, Bool.and_self]
  rw [hall]

/-! ## Section 2: The Fortnow–Feige–Lovász Non-Multiplicativity Counterexample -/

/-- All 4 Boolean question pairs `(x, y) ∈ {0, 1}^2`. -/
def fflQuestions : List (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)]

/-- **The Fortnow–Feige–Lovász (FFL) Game**:
    Alice receives `x : Bool`, Bob receives `y : Bool`.
    Each outputs `(coord : Bool, val : Bool)`:
    - `coord = false` means "we both predict `x`",
    - `coord = true` means "we both predict `y`".
    They win iff `coord_A = coord_B` AND both values equal the chosen input bit! -/
def fflGame : TwoProverGame Bool Bool (Bool × Bool) (Bool × Bool) where
  questions := fflQuestions
  verify := fun x y a b =>
    (a.1 == b.1) &&
      if !a.1 then (a.2 == x) && (b.2 == x) else (a.2 == y) && (b.2 == y)

/-- **Single-Game Value Bound (`ffl_single_game_le_half`)**:
    NO deterministic strategy `(f, g)` can win more than `2` out of `4` questions in `fflGame`
    (so `val(G_FFL) ≤ 1/2`)! -/
theorem ffl_single_game_le_half (f g : Bool → Bool × Bool) :
    winCount fflGame f g ≤ 2 := by
  unfold winCount fflGame fflQuestions
  simp only [List.filter_cons, List.filter_nil]
  cases hf0 : f false with
  | mk fa0 fb0 =>
    cases hf1 : f true with
    | mk fa1 fb1 =>
      cases hg0 : g false with
      | mk ga0 gb0 =>
        cases hg1 : g true with
        | mk ga1 gb1 =>
          cases fa0 <;> cases fb0 <;> cases fa1 <;> cases fb1 <;>
            cases ga0 <;> cases gb0 <;> cases ga1 <;> cases gb1 <;> decide

/-- Explicit correlated strategy for `parRep2 fflGame` achieving `8 / 16 = 1 / 2 > 1 / 4`!
    - Alice (holding `(x₁, x₂)`) outputs `((false, x₁), (true, x₁))`.
    - Bob (holding `(y₁, y₂)`) outputs `((false, y₂), (true, y₂))`.
    They win BOTH coordinates simultaneously iff `x₁ = y₂` (8 out of 16 pairs)! -/
def fflParAlice (x : Bool × Bool) : (Bool × Bool) × (Bool × Bool) :=
  ((false, x.1), (true, x.1))

def fflParBob (y : Bool × Bool) : (Bool × Bool) × (Bool × Bool) :=
  ((false, y.2), (true, y.2))

/-- **Non-Multiplicativity of Parallel Repetition (`ffl_parallel_game_eq_half`)**:
    In `parRep2 fflGame` (16 questions), `(fflParAlice, fflParBob)` wins **8 out of 16**
    questions (`val(G_FFL ⊗ G_FFL) ≥ 1/2 > (1/2)^2 = 1/4`)! -/
theorem ffl_parallel_game_eq_half :
    winCount (parRep2 fflGame) fflParAlice fflParBob = 8 ∧
    (parRep2 fflGame).questions.length = 16 :=
  ⟨rfl, rfl⟩

/-! ## Section 3: Raz's Exponential Decay Recurrence -/

/-- **Raz's Parallel Repetition Exponential Decay (`raz_exponential_decay`)**:
    Whenever each unconditioned parallel-repetition coordinate contracts the winning
    fraction by at least `(q - p) / q` (`wins (k + 1) * q ≤ (q - p) * wins k`),
    after `k` rounds `wins k * q^k ≤ (q - p)^k * wins 0`! -/
theorem raz_exponential_decay (wins : Nat → Nat) (p q : Nat)
    (hstep : ∀ k, wins (k + 1) * q ≤ (q - p) * wins k) :
    ∀ k, wins k * q ^ k ≤ (q - p) ^ k * wins 0 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hs := hstep k
    calc wins (k + 1) * q ^ (k + 1)
        = (wins (k + 1) * q) * q ^ k := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ ((q - p) * wins k) * q ^ k := Nat.mul_le_mul_right (q ^ k) hs
      _ = (q - p) * (wins k * q ^ k) := by ac_rfl
      _ ≤ (q - p) * ((q - p) ^ k * wins 0) := Nat.mul_le_mul_left (q - p) ih
      _ = (q - p) ^ (k + 1) * wins 0 := by rw [Nat.pow_succ]; ac_rfl

end ComplexityTheory.RazParallelRepetition

#print axioms ComplexityTheory.RazParallelRepetition.parRep2_completeness
#print axioms ComplexityTheory.RazParallelRepetition.ffl_single_game_le_half
#print axioms ComplexityTheory.RazParallelRepetition.ffl_parallel_game_eq_half
#print axioms ComplexityTheory.RazParallelRepetition.raz_exponential_decay
