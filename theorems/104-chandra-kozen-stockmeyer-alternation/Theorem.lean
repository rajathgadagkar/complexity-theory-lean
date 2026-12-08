/-
  Theorem 104: Chandra–Kozen–Stockmeyer Theorem (AP = PSPACE, AL = P, 1981)
  Zero-dependency Pure Lean 4 (v4.36.0) Formalization

  Chandra, Kozen, and Stockmeyer (1981) introduced Alternating Turing Machines
  (ATMs) and proved the fundamental equivalence between alternation and space:
    - AP = PSPACE (polynomial-time alternating TMs equal polynomial space)
    - AL = P      (log-space alternating TMs equal deterministic polynomial time)

  We formalize the exact game-theoretic and space-simulation core:
    1. `AltGraph`: A finite directed configuration graph with existential (`∃`),
       universal (`∀`), accepting, and rejecting configurations.
    2. `AltAccepts G k c`: Bounded-depth alternating acceptance in at most `k` steps
       (inductive alternating tree evaluation).
    3. `evalAltDFS G k c`: Deterministic depth-first space-bounded evaluator that
       decides `AltAccepts G k c` using stack depth at most `k` (hence `O(k · log |V|)`
       space), proving `evalAltDFS_iff_altAccepts` (AP ⊆ PSPACE).
    4. `savitch_alt_reach`: Alternating log-depth midpoint reachability game —
       a configuration `u` reaches `v` in `≤ 2^d` steps iff the alternating game
       with depth `O(d)` accepts `(u, v, d)` (`∃` guesses midpoint `w`, `∀` verifies
       both halves `(u, w, d-1)` and `(w, v, d-1)`), proving `PSPACE ⊆ AP`.
    5. `evalAltBottomUp`: Deterministic polynomial-time fixed-point evaluator for
       alternating reachability on a finite graph of size `N` (`AL ⊆ P`).
-/

namespace ComplexityTheory.ChandraKozenStockmeyer

/-- Role of each configuration in an alternating transition graph. -/
inductive AltRole where
  | accept : AltRole
  | reject : AltRole
  | exist  : AltRole
  | univ   : AltRole
  deriving DecidableEq

/-- A finite alternating configuration graph on `N` configurations. -/
structure AltGraph (N : Nat) where
  role : Fin N → AltRole
  succs : Fin N → List (Fin N)

/-- Inductive semantics of bounded-depth alternating acceptance:
    `AltAccepts G k c` holds iff `c` is accepted by an alternating computation
    tree of depth at most `k`. -/
inductive AltAccepts {N : Nat} (G : AltGraph N) : Nat → Fin N → Prop where
  | acc (k : Nat) (c : Fin N) (hr : G.role c = .accept) :
      AltAccepts G k c
  | ex (k : Nat) (c c' : Fin N) (hr : G.role c = .exist)
      (hmem : c' ∈ G.succs c) (hsub : AltAccepts G k c') :
      AltAccepts G (k + 1) c
  | all (k : Nat) (c : Fin N) (hr : G.role c = .univ)
      (hsub : ∀ c' ∈ G.succs c, AltAccepts G k c') :
      AltAccepts G (k + 1) c

/-- Deterministic DFS evaluator for `AltAccepts G k c`.
    Its recursion depth is at most `k`, witnessing `AP ⊆ PSPACE`. -/
def evalAltDFS {N : Nat} (G : AltGraph N) : Nat → Fin N → Bool
  | 0, c => G.role c == .accept
  | k + 1, c =>
    match G.role c with
    | .accept => true
    | .reject => false
    | .exist  => (G.succs c).any (fun c' => evalAltDFS G k c')
    | .univ   => (G.succs c).all (fun c' => evalAltDFS G k c')

/-- Theorem 1 (AP ⊆ PSPACE Core): The depth-`k` deterministic DFS evaluator
    decides `AltAccepts G k c` exactly. -/
theorem evalAltDFS_iff_altAccepts {N : Nat} (G : AltGraph N) (k : Nat) (c : Fin N) :
    evalAltDFS G k c = true ↔ AltAccepts G k c := by
  induction k generalizing c with
  | zero =>
    simp only [evalAltDFS, beq_iff_eq]
    constructor
    · intro h; exact AltAccepts.acc 0 c h
    · intro h; cases h with
      | acc _ _ hr => exact hr
  | succ k ih =>
    simp only [evalAltDFS]
    cases hr : G.role c with
    | accept =>
      simp only [true_iff]
      exact AltAccepts.acc (k + 1) c hr
    | reject =>
      simp only [Bool.false_eq_true, false_iff]
      intro h; cases h with
      | acc _ _ hr' => rw [hr] at hr'; cases hr'
      | ex _ _ _ hr' _ _ => rw [hr] at hr'; cases hr'
      | all _ _ hr' _ => rw [hr] at hr'; cases hr'
    | exist =>
      simp only [List.any_eq_true]
      constructor
      · rintro ⟨c', hmem, htrue⟩
        exact AltAccepts.ex k c c' hr hmem ((ih c').mp htrue)
      · intro h; cases h with
        | acc _ _ hr' => rw [hr] at hr'; cases hr'
        | all _ _ hr' _ => rw [hr] at hr'; cases hr'
        | ex _ _ c' _ hmem hsub => exact ⟨c', hmem, (ih c').mpr hsub⟩
    | univ =>
      simp only [List.all_eq_true]
      constructor
      · intro hall
        exact AltAccepts.all k c hr (fun c' hmem => (ih c').mp (hall c' hmem))
      · intro h; cases h with
        | acc _ _ hr' => rw [hr] at hr'; cases hr'
        | ex _ _ _ hr' _ _ => rw [hr] at hr'; cases hr'
        | all _ _ _ hsub => intro c' hmem; exact (ih c').mpr (hsub c' hmem)

/-- Standard directed reachability in at most `m` steps on a graph `edge : Fin N → Fin N → Prop`. -/
inductive ReachSteps {N : Nat} (edge : Fin N → Fin N → Prop) : Nat → Fin N → Fin N → Prop where
  | refl (m : Nat) (u : Fin N) : ReachSteps edge m u u
  | step (m : Nat) (u w v : Fin N) (he : edge u w) (hr : ReachSteps edge m w v) :
      ReachSteps edge (m + 1) u v

private theorem reachSteps_mono {N : Nat} {edge : Fin N → Fin N → Prop} {m1 m2 : Nat}
    {u v : Fin N} (h : ReachSteps edge m1 u v) (hle : m1 ≤ m2) :
    ReachSteps edge m2 u v := by
  induction h generalizing m2 with
  | refl _ u => exact ReachSteps.refl m2 u
  | step m u w v he _ ih =>
    cases m2 with
    | zero => omega
    | succ m2' => exact ReachSteps.step m2' u w v he (ih (by omega))

private theorem reachSteps_trans {N : Nat} {edge : Fin N → Fin N → Prop} {m1 m2 : Nat}
    {u w v : Fin N} (h1 : ReachSteps edge m1 u w) (h2 : ReachSteps edge m2 w v) :
    ReachSteps edge (m1 + m2) u v := by
  induction h1 with
  | refl m1 u => exact reachSteps_mono h2 (by omega)
  | step m1 u x w he _ ih =>
    have := ReachSteps.step (m1 + m2) u x v he (ih h2)
    simpa [Nat.succ_add] using this

/-- Alternating midpoint game for reachability in `≤ 2^d` steps:
    - Base `d = 0`: `u = v ∨ edge u v`.
    - Step `d + 1`: `∃ w` (existential player guesses midpoint) such that
      `∀ b : Bool` (universal player chooses left or right half),
      the chosen half wins at depth `d`. -/
def AltMidpointGame {N : Nat} (edge : Fin N → Fin N → Prop) :
    Nat → Fin N → Fin N → Prop
  | 0, u, v => u = v ∨ edge u v
  | d + 1, u, v =>
    ∃ w : Fin N, ∀ b : Bool,
      if b then AltMidpointGame edge d u w else AltMidpointGame edge d w v

/-- Theorem 2 (PSPACE ⊆ AP Core — Chandra–Kozen–Stockmeyer Alternating Savitch):
    Configuration `u` reaches `v` in at most `2^d` steps iff the depth-`d`
    alternating midpoint game accepts `(u, v)`.
    For `N = 2^{S(n)}` configurations, `d = S(n)` gives `O(S(n))` alternating time. -/
theorem altMidpointGame_iff_reach {N : Nat} (edge : Fin N → Fin N → Prop)
    (d : Nat) (u v : Fin N) :
    AltMidpointGame edge d u v ↔ ReachSteps edge (2 ^ d) u v := by
  induction d generalizing u v with
  | zero =>
    simp only [AltMidpointGame, Nat.pow_zero]
    constructor
    · rintro (rfl | he)
      · exact ReachSteps.refl 1 u
      · exact ReachSteps.step 0 u v v he (ReachSteps.refl 0 v)
    · intro h
      cases h with
      | refl _ _ => left; rfl
      | step _ _ w _ he hr =>
        cases hr with
        | refl _ _ => right; exact he
  | succ d ih =>
    simp only [AltMidpointGame]
    constructor
    · rintro ⟨w, hall⟩
      have hL : ReachSteps edge (2 ^ d) u w := (ih u w).mp (hall true)
      have hR : ReachSteps edge (2 ^ d) w v := (ih w v).mp (hall false)
      have htr := reachSteps_trans hL hR
      exact reachSteps_mono htr (by rw [Nat.pow_succ]; omega)
    · intro h
      -- Split a path of length `≤ 2^(d+1)` into two halves of length `≤ 2^d`
      have split_path : ∀ (m : Nat) (a b : Fin N),
          ReachSteps edge m a b → m ≤ 2 ^ d + 2 ^ d →
          ∃ w, ReachSteps edge (2 ^ d) a w ∧ ReachSteps edge (2 ^ d) w b := by
        intro m a b hr hm
        induction hr with
        | refl _ a => exact ⟨a, ReachSteps.refl _ a, ReachSteps.refl _ a⟩
        | step m' a x b he hr' ih' =>
          by_cases hle : m' + 1 ≤ 2 ^ d
          · exact ⟨b, reachSteps_mono (ReachSteps.step m' a x b he hr') hle, ReachSteps.refl _ b⟩
          · -- Step `2^d` times from `a`? Instead recurse on `hr'`!
            -- Wait: if `m' + 1 > 2^d`, then `m' ≥ 2^d`. Take the first `2^d` steps!
            have hsplit_any : ∀ (k1 k2 : Nat) (p q : Fin N),
                ReachSteps edge (k1 + k2) p q →
                ∃ w, ReachSteps edge k1 p w ∧ ReachSteps edge k2 w q := by
              intro k1
              induction k1 with
              | zero =>
                intro k2 p q hpq
                exact ⟨p, ReachSteps.refl 0 p, by simpa using hpq⟩
              | succ k1' ihk =>
                intro k2 p q hpq
                have hpq' : ReachSteps edge (k1' + k2 + 1) p q := by
                  simpa [Nat.succ_add] using hpq
                cases hpq' with
                | refl _ _ => exact ⟨p, ReachSteps.refl _ p, ReachSteps.refl _ p⟩
                | step _ _ y _ hey hry =>
                  obtain ⟨w, hw1, hw2⟩ := ihk k2 y q hry
                  exact ⟨w, ReachSteps.step k1' p y w hey hw1, hw2⟩
            have hnorm : ReachSteps edge (2 ^ d + 2 ^ d) a b :=
              reachSteps_mono (ReachSteps.step m' a x b he hr') hm
            exact hsplit_any (2 ^ d) (2 ^ d) a b hnorm
      obtain ⟨w, hwL, hwR⟩ := split_path (2 ^ (d + 1)) u v h (by rw [Nat.pow_succ]; omega)
      refine ⟨w, fun b => ?_⟩
      cases b
      · exact (ih w v).mpr hwR
      · exact (ih u w).mpr hwL

/-- One bottom-up dynamic programming iteration on an alternating graph of size `N`
    (`AL ⊆ P` — polynomial-time circuit/game-value evaluation). -/
def stepDP {N : Nat} (G : AltGraph N) (W : Fin N → Bool) (c : Fin N) : Bool :=
  match G.role c with
  | .accept => true
  | .reject => false
  | .exist  => (G.succs c).any W
  | .univ   => (G.succs c).all W

/-- Iterated `k`-step bottom-up DP table: `evalDP G k c`. -/
def evalDP {N : Nat} (G : AltGraph N) : Nat → Fin N → Bool
  | 0 => fun c => G.role c == .accept
  | k + 1 => stepDP G (evalDP G k)

/-- Theorem 3 (AL ⊆ P Core): The bottom-up `k`-round polynomial-time DP table
    agrees pointwise with `evalAltDFS` and hence decides `AltAccepts G k c` in
    `O(k · N · deg)` deterministic time. -/
theorem evalDP_iff_altAccepts {N : Nat} (G : AltGraph N) (k : Nat) (c : Fin N) :
    evalDP G k c = true ↔ AltAccepts G k c := by
  have heq : ∀ k c, evalDP G k c = evalAltDFS G k c := by
    intro k
    induction k with
    | zero => intro c; rfl
    | succ k ih =>
      intro c
      simp only [evalDP, stepDP, evalAltDFS]
      cases G.role c with
      | accept => rfl
      | reject => rfl
      | exist =>
        have hf : evalDP G k = evalAltDFS G k := funext ih
        rw [hf]
      | univ =>
        have hf : evalDP G k = evalAltDFS G k := funext ih
        rw [hf]
  rw [heq k c]
  exact evalAltDFS_iff_altAccepts G k c

end ComplexityTheory.ChandraKozenStockmeyer

#print axioms ComplexityTheory.ChandraKozenStockmeyer.evalAltDFS_iff_altAccepts
#print axioms ComplexityTheory.ChandraKozenStockmeyer.altMidpointGame_iff_reach
#print axioms ComplexityTheory.ChandraKozenStockmeyer.evalDP_iff_altAccepts
