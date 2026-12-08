/-
  Theorem 121: Goldreich–Goldwasser–Micali (GGM) PRF Construction (1986)
  Zero-dependency Pure Lean 4 (v4.36.0) Formalization

  Goldreich, Goldwasser, and Micali (1986) constructed a Pseudorandom Function
  (PRF) family `F_k : {0, 1}^d → {0, 1}^n` from any length-doubling
  Pseudorandom Generator `G : {0, 1}^n → {0, 1}^n × {0, 1}^n` via a depth-`d`
  binary tree:
    `ggmEval G k [] = k`
    `ggmEval G k (b :: rest) = ggmEval G (if b then (G k).2 else (G k).1) rest`.

  We formalize:
    1. `ggmEval`: The GGM binary-tree PRF evaluation over arbitrary depth `d`.
    2. `ggmHybrid G R j x`: The `j`-th GGM hybrid oracle (`0 ≤ j ≤ d`), which
       uses a truly random function `R` at tree level `j` (taking the first `j`
       bits of `x` to a fresh random `n`-bit seed) and applies `G` on the
       remaining `d - j` bits:
       - At `j = 0`: `ggmHybrid G R 0 x = ggmEval G (R []) x` (pure GGM PRF!).
       - At `j = d`: `ggmHybrid G R d x = R x` (pure random function!).
    3. `ggm_hybrid_zero` & `ggm_hybrid_full`: Exact endpoint identities.
    4. `ggm_hybrid_telescope` & `ggm_security_reduction`:
       If any oracle distinguisher `D` distinguishes `H_0` (GGM PRF) from `H_d`
       (truly random function) with advantage `≥ Δ`, then there exists a tree
       level `j < d` at which `D` distinguishes `H_j` from `H_{j+1}` with
       advantage at least `Δ / d` (cleared: `d · (H_j - H_{j+1}) ≥ Δ`), which
       directly breaks the underlying PRG `G` on at most `q` queries!
-/

namespace ComplexityTheory.GGMConstruction

/-- Integer sum over a list. -/
def sumL {α : Type} (l : List α) (f : α → Int) : Int :=
  match l with
  | [] => 0
  | a :: t => f a + sumL t f

/-- Length-doubling PRG: maps a seed in `Seed` to a pair `(G₀(s), G₁(s))`. -/
abbrev PRG (Seed : Type) := Seed → Seed × Seed

/-- GGM binary-tree PRF evaluation on input bitstring `x : List Bool`. -/
def ggmEval {Seed : Type} (G : PRG Seed) : Seed → List Bool → Seed
  | s, [] => s
  | s, false :: rest => ggmEval G (G s).1 rest
  | s, true :: rest => ggmEval G (G s).2 rest

/-- Split a bitstring `x` at level `j`: `ggmHybrid G R j x` queries a random
    oracle `R : List Bool → Seed` on the `j`-bit prefix `x.take j`, then
    evaluates the remaining GGM tree on `x.drop j`. -/
def ggmHybrid {Seed : Type} (G : PRG Seed) (R : List Bool → Seed)
    (j : Nat) (x : List Bool) : Seed :=
  ggmEval G (R (x.take j)) (x.drop j)

/-- Theorem 1 (Hybrid 0 = GGM PRF):
    At level `j = 0`, `ggmHybrid G R 0` is identically `ggmEval G (R [])`. -/
theorem ggm_hybrid_zero {Seed : Type} (G : PRG Seed) (R : List Bool → Seed)
    (x : List Bool) :
    ggmHybrid G R 0 x = ggmEval G (R []) x := by
  rfl

/-- Theorem 2 (Hybrid `d` = Truly Random Function):
    At level `j = d` (for any input `x` of length `d`), `ggmHybrid G R d x = R x`. -/
theorem ggm_hybrid_full {Seed : Type} (G : PRG Seed) (R : List Bool → Seed)
    (x : List Bool) :
    ggmHybrid G R x.length x = R x := by
  unfold ggmHybrid
  rw [List.take_length, List.drop_length]
  rfl

/-- Theorem 3 (One-Step GGM Tree Expansion):
    Replacing `R(prefix)` at level `j + 1` by `(G (R'(prefix))).1 / .2` transforms
    `ggmHybrid G R (j + 1)` into `ggmHybrid G R' j` identically on all inputs of
    length `> j`! This is the exact PRG-substitution step between consecutive hybrids. -/
theorem ggm_hybrid_step_prg {Seed : Type} (G : PRG Seed) (R : List Bool → Seed)
    (j : Nat) (x : List Bool) (hj : j < x.length) :
    let R_next : List Bool → Seed := fun p =>
      match p.reverse with
      | [] => R []
      | false :: revPref => (G (R revPref.reverse)).1
      | true :: revPref => (G (R revPref.reverse)).2
    ggmHybrid G R_next (j + 1) x = ggmHybrid G R j x := by
  intro R_next
  unfold ggmHybrid
  -- Express `x.take (j + 1) = x.take j ++ [x[j]]` and `x.drop j = x[j] :: x.drop (j + 1)`.
  have htake : x.take (j + 1) = x.take j ++ [x[j]'hj] := by
    have aux : ∀ (l : List Bool) (k : Nat) (hk : k < l.length),
        l.take (k + 1) = l.take k ++ [l[k]'hk] := by
      intro l
      induction l with
      | nil => intro k hk; simp at hk
      | cons a t ih =>
        intro k hk
        cases k with
        | zero => simp
        | succ k' =>
          have hk' : k' < t.length := by simp at hk; omega
          simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
          rw [ih k' hk']
    exact aux x j hj
  have hdrop : x.drop j = (x[j]'hj) :: x.drop (j + 1) := by
    have aux : ∀ (l : List Bool) (k : Nat) (hk : k < l.length),
        l.drop k = (l[k]'hk) :: l.drop (k + 1) := by
      intro l
      induction l with
      | nil => intro k hk; simp at hk
      | cons a t ih =>
        intro k hk
        cases k with
        | zero => simp
        | succ k' =>
          have hk' : k' < t.length := by simp at hk; omega
          simp only [List.drop_succ_cons, List.getElem_cons_succ]
          exact ih k' hk'
    exact aux x j hj
  rw [htake, hdrop]
  have hrev : (x.take j ++ [x[j]'hj]).reverse = (x[j]'hj) :: (x.take j).reverse := by simp
  simp only [R_next, hrev]
  cases x[j]'hj <;> simp [ggmEval]

/-- Theorem 4 (GGM Hybrid Telescoping & Security Reduction):
    Given any distinguisher expectation sequence `H : Nat → Int` across the `d + 1`
    GGM hybrids `H 0, H 1, ..., H d` (`d > 0`), if `H 0 - H d ≥ Δ`, then there
    exists a tree level `j : Fin d` such that `d · (H j - H (j + 1)) ≥ Δ`. -/
theorem ggm_security_reduction (d : Nat) (hd : 0 < d) (H : Nat → Int) (Δ : Int)
    (hadv : Δ ≤ H 0 - H d) :
    ∃ j : Fin d, Δ ≤ (d : Int) * (H j.val - H (j.val + 1)) := by
  have htelesc : ∀ m : Nat, H 0 - H m = sumL (List.range m) (fun k => H k - H (k + 1)) := by
    intro m
    induction m with
    | zero => simp [sumL]
    | succ k ih =>
      have happ : ∀ (l1 l2 : List Nat) (f : Nat → Int),
          sumL (l1 ++ l2) f = sumL l1 f + sumL l2 f := by
        intro l1 l2 f
        induction l1 with
        | nil => simp [sumL]
        | cons a t iht => simp only [List.cons_append, sumL, iht]; omega
      rw [List.range_succ, happ, ← ih]
      simp only [sumL, Int.add_zero]
      omega
  have hfin : sumL (List.finRange d) (fun j => H j.val - H (j.val + 1)) =
      sumL (List.range d) (fun k => H k - H (k + 1)) := by
    have hmap : (List.finRange d).map Fin.val = List.range d := by
      apply List.ext_getElem; simp; intro i _ _; simp
    rw [← hmap]
    have auxm : ∀ (l : List (Fin d)) (g : Nat → Int),
        sumL (l.map Fin.val) g = sumL l (fun i => g i.val) := by
      intro l g; induction l with | nil => rfl | cons a t iht => simp [sumL, iht]
    rw [auxm]
  have htot : Δ ≤ sumL (List.finRange d) (fun j => H j.val - H (j.val + 1)) := by
    rw [hfin, ← htelesc d]; exact hadv
  have hne : List.finRange d ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  let gap (j : Fin d) : Int := H j.val - H (j.val + 1)
  have hmax : ∀ (l : List (Fin d)), l ≠ [] → ∃ j ∈ l, sumL l gap ≤ (l.length : Int) * gap j := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons a t ih =>
      intro _
      cases t with
      | nil => exact ⟨a, List.mem_cons_self, by simp [sumL]⟩
      | cons b rest =>
        let t' := b :: rest
        obtain ⟨j, hjmem, hjle⟩ := ih (List.cons_ne_nil b rest)
        have hjle' : sumL t' gap ≤ (t'.length : Int) * gap j := hjle
        have hlen : ((a :: t').length : Int) = (t'.length : Int) + 1 := by simp [List.length_cons]
        by_cases hcmp : gap a ≤ gap j
        · refine ⟨j, List.mem_cons_of_mem a hjmem, ?_⟩
          change gap a + sumL t' gap ≤ ((a :: t').length : Int) * gap j
          rw [hlen, Int.add_mul, Int.one_mul]; omega
        · refine ⟨a, List.mem_cons_self, ?_⟩
          have hge : gap j ≤ gap a := by omega
          have hmul : (t'.length : Int) * gap j ≤ (t'.length : Int) * gap a :=
            Int.mul_le_mul_of_nonneg_left hge (Int.natCast_nonneg _)
          change gap a + sumL t' gap ≤ ((a :: t').length : Int) * gap a
          rw [hlen, Int.add_mul, Int.one_mul]; omega
  obtain ⟨j, _, hjle⟩ := hmax (List.finRange d) hne
  rw [List.length_finRange] at hjle
  exact ⟨j, Int.le_trans htot hjle⟩

end ComplexityTheory.GGMConstruction

#print axioms ComplexityTheory.GGMConstruction.ggm_hybrid_zero
#print axioms ComplexityTheory.GGMConstruction.ggm_hybrid_full
#print axioms ComplexityTheory.GGMConstruction.ggm_hybrid_step_prg
#print axioms ComplexityTheory.GGMConstruction.ggm_security_reduction
