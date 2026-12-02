/-!
# Theorem 4: Savitch's Midpoint Reachability Recursion and PSPACE = NPSPACE

This file formalizes Savitch's Theorem (1970):
1. Directed path lengths (`PathLen`), bounded reachability (`ReachWithin`),
   and power-of-two reachability (`ReachPow G u v i`).
2. Base case (`reachPow_zero_iff`): `Reach(u, v, 0) ↔ u = v ∨ (u, v) ∈ E`.
3. Midpoint recursion (`reachPow_succ_iff`):
   `Reach(u, v, i + 1) ↔ ∃ w, Reach(u, w, i) ∧ Reach(w, v, i)`.
4. Pigeonhole simple-path shortening (`reachable_iff_reachWithin_pred`):
   in any `n`-vertex directed graph, `t` is reachable from `s` iff it is
   reachable in at most `n - 1` steps.
5. Logarithmic depth completeness (`reachable_iff_reachPow`):
   if `n ≤ 2^i`, then `Reachable G s t ↔ ReachPow G s t i`.
6. Correctness of Savitch's recursive algorithm (`savitchRec_iff_reachPow`).
7. Complexity-class corollary (`pspace_eq_npspace`):
   from `DSPACE(s) ⊆ NSPACE(s)` and `NSPACE(s) ⊆ DSPACE(s²)`, `PSPACE = NPSPACE`.

Zero external dependencies; verified in pure Lean 4.
-/

namespace ComplexityTheory.Savitch

/-! ### Part 1: Directed Graphs, Paths, and Midpoint Recursion -/

/-- A directed graph on vertex set `Fin n`. -/
structure DiGraph (n : Nat) where
  edge : Fin n → Fin n → Prop

/-- A directed walk of exact length `k` from `u` to `v`. -/
inductive PathLen {n : Nat} (G : DiGraph n) : Nat → Fin n → Fin n → Prop where
  | zero (u : Fin n) : PathLen G 0 u u
  | succ {k : Nat} {u v w : Fin n} : G.edge u v → PathLen G k v w → PathLen G (k + 1) u w

/-- Concatenation of two directed walks. -/
theorem PathLen.append {n : Nat} {G : DiGraph n} {k₁ k₂ : Nat} {u v w : Fin n}
    (p₁ : PathLen G k₁ u v) (p₂ : PathLen G k₂ v w) :
    PathLen G (k₁ + k₂) u w := by
  induction p₁ with
  | zero _ =>
    simpa [Nat.zero_add] using p₂
  | succ he _ ih =>
    rw [Nat.succ_add]
    exact PathLen.succ he (ih p₂)

/-- Splitting a walk of length `k₁ + k₂` at step `k₁`. -/
theorem PathLen.split {n : Nat} {G : DiGraph n} {k₁ k₂ : Nat} {u w : Fin n}
    (p : PathLen G (k₁ + k₂) u w) :
    ∃ v : Fin n, PathLen G k₁ u v ∧ PathLen G k₂ v w := by
  induction k₁ generalizing u with
  | zero =>
    simp only [Nat.zero_add] at p
    exact ⟨u, PathLen.zero u, p⟩
  | succ k₁ ih =>
    rw [Nat.succ_add] at p
    cases p with
    | succ he p' =>
      obtain ⟨v, p₁, p₂⟩ := ih p'
      exact ⟨v, PathLen.succ he p₁, p₂⟩

/-- `ReachWithin G d u v` holds iff there is a directed walk of length `≤ d` from `u` to `v`. -/
def ReachWithin {n : Nat} (G : DiGraph n) (d : Nat) (u v : Fin n) : Prop :=
  ∃ k ≤ d, PathLen G k u v

/-- `ReachPow G u v i` holds iff there is a walk of length `≤ 2^i` from `u` to `v`. -/
def ReachPow {n : Nat} (G : DiGraph n) (u v : Fin n) (i : Nat) : Prop :=
  ReachWithin G (2 ^ i) u v

/-- Unrestricted directed reachability. -/
def Reachable {n : Nat} (G : DiGraph n) (u v : Fin n) : Prop :=
  ∃ k, PathLen G k u v

/-- Lemma 5.2(a): Base case `Reach(u, v, 0) ↔ u = v ∨ (u, v) ∈ E`. -/
theorem reachPow_zero_iff {n : Nat} (G : DiGraph n) (u v : Fin n) :
    ReachPow G u v 0 ↔ u = v ∨ G.edge u v := by
  constructor
  · rintro ⟨k, hk, p⟩
    simp only [Nat.pow_zero] at hk
    cases p with
    | zero _ => exact Or.inl rfl
    | succ he p' =>
      cases p' with
      | zero _ => exact Or.inr he
      | succ _ _ => omega
  · intro h
    cases h with
    | inl heq =>
      subst heq
      exact ⟨0, by simp, PathLen.zero u⟩
    | inr he =>
      exact ⟨1, by simp, PathLen.succ he (PathLen.zero v)⟩

/-- Lemma 5.2(b): Midpoint recursion
    `Reach(u, v, i + 1) ↔ ∃ w, Reach(u, w, i) ∧ Reach(w, v, i)`. -/
theorem reachPow_succ_iff {n : Nat} (G : DiGraph n) (u v : Fin n) (i : Nat) :
    ReachPow G u v (i + 1) ↔ ∃ w : Fin n, ReachPow G u w i ∧ ReachPow G w v i := by
  constructor
  · rintro ⟨k, hk, p⟩
    have hpow : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by
      rw [Nat.pow_succ]
      omega
    let k₁ := k / 2
    let k₂ := k - k₁
    have hsum : k₁ + k₂ = k := by omega
    have hk₁ : k₁ ≤ 2 ^ i := by omega
    have hk₂ : k₂ ≤ 2 ^ i := by omega
    rw [← hsum] at p
    obtain ⟨w, p₁, p₂⟩ := p.split
    exact ⟨w, ⟨k₁, hk₁, p₁⟩, ⟨k₂, hk₂, p₂⟩⟩
  · rintro ⟨w, ⟨k₁, hk₁, p₁⟩, ⟨k₂, hk₂, p₂⟩⟩
    refine ⟨k₁ + k₂, ?_, p₁.append p₂⟩
    rw [Nat.pow_succ]
    omega

/-! ### Part 2: Pigeonhole Principle and Simple-Path Shortening -/

/-- A concrete walk of length `k` as a list of `k + 1` vertices. -/
def PathWalk {n : Nat} (G : DiGraph n) (k : Nat) (u v : Fin n) : Prop :=
  ∃ f : Fin (k + 1) → Fin n,
    f ⟨0, Nat.zero_lt_succ k⟩ = u ∧
    f ⟨k, Nat.lt_succ_self k⟩ = v ∧
    ∀ (j : Nat) (hj : j < k),
      G.edge (f ⟨j, Nat.lt_succ_of_lt hj⟩) (f ⟨j + 1, Nat.succ_lt_succ hj⟩)

theorem pathLen_to_walk {n : Nat} {G : DiGraph n} {k : Nat} {u v : Fin n}
    (p : PathLen G k u v) : PathWalk G k u v := by
  induction p with
  | zero u =>
    refine ⟨fun _ => u, rfl, rfl, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
  | @succ k u x v he _ ih =>
    obtain ⟨f, hf0, hfk, hfedge⟩ := ih
    let g : Fin (k + 2) → Fin n := fun i =>
      if h0 : i.val = 0 then u
      else f ⟨i.val - 1, by omega⟩
    refine ⟨g, by simp [g], ?_, ?_⟩
    · simp only [g, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceDIte]
      simpa using hfk
    · intro j hj
      cases j with
      | zero =>
        simp only [g, ↓reduceDIte, Nat.sub_self]
        rw [hf0]
        exact he
      | succ j' =>
        simp only [g, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
        exact hfedge j' (Nat.lt_of_succ_lt_succ hj)

theorem walk_to_pathLen {n : Nat} {G : DiGraph n} :
    ∀ {k : Nat} {u v : Fin n}, PathWalk G k u v → PathLen G k u v := by
  intro k
  induction k with
  | zero =>
    rintro u v ⟨f, hf0, hfk, _⟩
    have : u = v := hf0.symm.trans hfk
    subst this
    exact PathLen.zero u
  | succ k ih =>
    rintro u v ⟨f, hf0, hfk, hfedge⟩
    have he : G.edge u (f ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ k)⟩) := by
      rw [← hf0]
      exact hfedge 0 (Nat.zero_lt_succ k)
    let f' : Fin (k + 1) → Fin n := fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    have hrest : PathWalk G k (f ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ k)⟩) v := by
      refine ⟨f', rfl, hfk, fun j hj => ?_⟩
      exact hfedge (j + 1) (Nat.succ_lt_succ hj)
    exact PathLen.succ he (ih hrest)

/-- Finite Pigeonhole Principle: any function `Fin (n + 1) → Fin n` has a collision. -/
theorem pigeonhole : ∀ {n : Nat} (f : Fin (n + 1) → Fin n),
    ∃ i j : Fin (n + 1), i.val < j.val ∧ f i = f j := by
  intro n
  induction n with
  | zero =>
    intro f
    exact Fin.elim0 (f ⟨0, Nat.zero_lt_succ 0⟩)
  | succ n ih =>
    intro f
    by_cases hhit : ∃ i : Fin (n + 1), f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
    · obtain ⟨i, hi⟩ := hhit
      exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨n + 1, Nat.lt_succ_self (n + 1)⟩, i.isLt, hi⟩
    · -- Every value of f on `{0, ..., n}` avoids `last := f (n + 1)`, so we compress `Fin (n + 1) \ {last}` into `Fin n`.
      let last := f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
      have hne : ∀ i : Fin (n + 1), f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ last := by
        intro i heq
        exact hhit ⟨i, heq⟩
      let g : Fin (n + 1) → Fin n := fun i =>
        let y := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        if hlt : y.val < last.val then
          ⟨y.val, by omega⟩
        else
          ⟨y.val - 1, by
            have hyne : y.val ≠ last.val := fun h => hne i (Fin.ext h)
            omega⟩
      obtain ⟨i, j, hlt_ij, hgeq⟩ := ih g
      refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hlt_ij, ?_⟩
      have hval : (g i).val = (g j).val := congrArg Fin.val hgeq
      have hi_ne : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ last.val :=
        fun h => hne i (Fin.ext h)
      have hj_ne : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val ≠ last.val :=
        fun h => hne j (Fin.ext h)
      dsimp only [g] at hval
      apply Fin.ext
      by_cases hi : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < last.val <;>
        by_cases hj : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val < last.val <;>
        simp only [hi, hj, ↓reduceDIte] at hval <;> omega

/-- Any walk of length `k ≥ n` in an `n`-vertex graph can be strictly shortened. -/
theorem shorten_walk {n : Nat} {G : DiGraph n} {k : Nat} {u v : Fin n}
    (hk : n ≤ k) (p : PathLen G k u v) :
    ∃ k', k' < k ∧ PathLen G k' u v := by
  obtain ⟨f, hf0, hfk, hfedge⟩ := pathLen_to_walk p
  let f_prefix : Fin (n + 1) → Fin n := fun i => f ⟨i.val, by omega⟩
  obtain ⟨i, j, hij, hfeq⟩ := pigeonhole f_prefix
  let d := j.val - i.val
  have hd_pos : 0 < d := by omega
  have hd_le : d ≤ k := by omega
  let k' := k - d
  have hk'_lt : k' < k := by omega
  -- Construct shortened walk skipping the loop from `i` to `j`.
  let g : Fin (k' + 1) → Fin n := fun t =>
    if h : t.val ≤ i.val then
      f ⟨t.val, by omega⟩
    else
      f ⟨t.val + d, by omega⟩
  have hwalk : PathWalk G k' u v := by
    refine ⟨g, ?_, ?_, ?_⟩
    · simp only [g, Nat.zero_le, ↓reduceDIte]
      exact hf0
    · simp only [g]
      by_cases hk'i : k' ≤ i.val
      · -- Since `i < j ≤ n ≤ k`, we have `k' = k - (j - i) ≥ i`, so `k' = i` and `j = k`.
        have heq_ki : k' = i.val := by omega
        have heq_jk : j.val = k := by omega
        simp only [hk'i, ↓reduceDIte]
        have h1 : f ⟨k', by omega⟩ = f ⟨i.val, by omega⟩ := by
          congr 1; exact Fin.ext heq_ki
        have h2 : f ⟨i.val, by omega⟩ = f ⟨j.val, by omega⟩ := hfeq
        have h3 : f ⟨j.val, by omega⟩ = f ⟨k, Nat.lt_succ_self k⟩ := by
          congr 1; exact Fin.ext heq_jk
        exact h1.trans (h2.trans (h3.trans hfk))
      · simp only [hk'i, ↓reduceDIte]
        have hsum : k' + d = k := by omega
        have : f ⟨k' + d, by omega⟩ = f ⟨k, Nat.lt_succ_self k⟩ := by
          congr 1; exact Fin.ext hsum
        exact this.trans hfk
    · intro t ht
      dsimp only [g]
      by_cases ht1 : t + 1 ≤ i.val
      · have ht0 : t ≤ i.val := by omega
        simp only [ht0, ht1, ↓reduceDIte]
        exact hfedge t (by omega)
      · by_cases ht0 : t ≤ i.val
        · have hteq : t = i.val := by omega
          simp only [ht0, ht1, ↓reduceDIte]
          have h1 : f ⟨t, by omega⟩ = f ⟨j.val, by omega⟩ := by
            have : f ⟨t, by omega⟩ = f ⟨i.val, by omega⟩ := by
              congr 1; exact Fin.ext hteq
            exact this.trans hfeq
          have h2 : f ⟨t + 1 + d, by omega⟩ = f ⟨j.val + 1, by omega⟩ := by
            congr 1; apply Fin.ext; dsimp only [d]; omega
          rw [h1, h2]
          exact hfedge j.val (by omega)
        · simp only [ht0, ht1, ↓reduceDIte]
          have h2 : f ⟨t + 1 + d, by omega⟩ = f ⟨(t + d) + 1, by omega⟩ := by
            congr 1; apply Fin.ext; dsimp only [d]; omega
          rw [h2]
          exact hfedge (t + d) (by omega)
  exact ⟨k', hk'_lt, walk_to_pathLen hwalk⟩

/-- Every reachable pair in an `n`-vertex graph is connected by a path of length `< n`. -/
theorem reachable_iff_reachWithin_pred {n : Nat} (G : DiGraph n) (s t : Fin n) :
    Reachable G s t ↔ ReachWithin G (n - 1) s t := by
  constructor
  · rintro ⟨k, p⟩
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases hlt : k < n
      · exact ⟨k, by omega, p⟩
      · have hge : n ≤ k := by omega
        obtain ⟨k', hk', p'⟩ := shorten_walk hge p
        exact ih k' hk' p'
  · rintro ⟨k, _, p⟩
    exact ⟨k, p⟩

/-- Lemma 5.2(c): If `n ≤ 2^i` (e.g., `i = ⌈log₂ n⌉`), then
    `Reachable G s t ↔ ReachPow G s t i`. -/
theorem reachable_iff_reachPow {n : Nat} (G : DiGraph n) (s t : Fin n)
    (i : Nat) (hi : n ≤ 2 ^ i) :
    Reachable G s t ↔ ReachPow G s t i := by
  rw [reachable_iff_reachWithin_pred]
  constructor
  · rintro ⟨k, hk, p⟩
    exact ⟨k, by omega, p⟩
  · rintro ⟨k, _, p⟩
    exact (reachable_iff_reachWithin_pred G s t).mp ⟨k, p⟩

/-! ### Part 3: Savitch's Recursive Algorithm `R(u, v, i)` -/

/-- Decidable check whether some `w : Fin n` satisfies `P w = true`. -/
def existsFinAux {n : Nat} (P : Fin n → Bool) : (k : Nat) → k ≤ n → Bool
  | 0, _ => false
  | k + 1, hk => P ⟨k, hk⟩ || existsFinAux P k (Nat.le_of_succ_le hk)

def existsFin {n : Nat} (P : Fin n → Bool) : Bool :=
  existsFinAux P n (Nat.le_refl n)

theorem existsFinAux_eq_true {n : Nat} (P : Fin n → Bool) (k : Nat) (hk : k ≤ n) :
    existsFinAux P k hk = true ↔ ∃ w : Fin n, w.val < k ∧ P w = true := by
  induction k with
  | zero =>
    simp [existsFinAux]
  | succ k ih =>
    simp only [existsFinAux, Bool.or_eq_true, ih (Nat.le_of_succ_le hk)]
    constructor
    · rintro (h | ⟨w, hw, hpw⟩)
      · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, h⟩
      · exact ⟨w, Nat.lt_succ_of_lt hw, hpw⟩
    · rintro ⟨w, hw, hpw⟩
      by_cases heq : w.val = k
      · left
        have : w = ⟨k, hk⟩ := Fin.ext heq
        rw [← this]
        exact hpw
      · right
        exact ⟨w, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hw) heq, hpw⟩

theorem existsFin_eq_true {n : Nat} (P : Fin n → Bool) :
    existsFin P = true ↔ ∃ w : Fin n, P w = true := by
  rw [existsFin, existsFinAux_eq_true]
  constructor
  · rintro ⟨w, _, h⟩; exact ⟨w, h⟩
  · rintro ⟨w, h⟩; exact ⟨w, w.isLt, h⟩

/-- Savitch's recursive procedure `R(u, v, i)` on an adjacency matrix `adj`. -/
def savitchRec {n : Nat} (adj : Fin n → Fin n → Bool) : Fin n → Fin n → Nat → Bool
  | u, v, 0 => decide (u = v) || adj u v
  | u, v, i + 1 => existsFin (fun w => savitchRec adj u w i && savitchRec adj w v i)

/-- Theorem 5.3 (Correctness): `savitchRec adj u v i = true ↔ ReachPow G u v i`. -/
theorem savitchRec_iff_reachPow {n : Nat} (adj : Fin n → Fin n → Bool) (u v : Fin n) (i : Nat) :
    savitchRec adj u v i = true ↔
      ReachPow ⟨fun a b => adj a b = true⟩ u v i := by
  induction i generalizing u v with
  | zero =>
    rw [reachPow_zero_iff]
    simp [savitchRec]
  | succ i ih =>
    rw [reachPow_succ_iff]
    simp only [savitchRec, existsFin_eq_true, Bool.and_eq_true, ih]

/-! ### Part 4: Complexity-Class Corollary `PSPACE = NPSPACE` -/

/-- Abstract space-complexity model capturing `DSPACE`, `NSPACE`, `PSPACE`, and `NPSPACE`. -/
structure SpaceComplexityModel where
  Lang : Type
  DSPACE : (Nat → Nat) → Lang → Prop
  NSPACE : (Nat → Nat) → Lang → Prop
  /-- Deterministic machines are special cases of nondeterministic machines. -/
  dspace_subset_nspace : ∀ s L, DSPACE s L → NSPACE s L
  /-- Savitch's Theorem (1970): for `s(n) ≥ log n`, `NSPACE(s) ⊆ DSPACE(s²)`. -/
  savitch_inclusion : ∀ s L, (∀ n, Nat.log2 n ≤ s n) → NSPACE s L → DSPACE (fun n => (s n) ^ 2) L

def PSPACE (M : SpaceComplexityModel) (L : M.Lang) : Prop :=
  ∃ c ≥ 1, M.DSPACE (fun n => n ^ c) L

def NPSPACE (M : SpaceComplexityModel) (L : M.Lang) : Prop :=
  ∃ c ≥ 1, M.NSPACE (fun n => n ^ c) L

theorem log2_le_pow (n c : Nat) (hc : c ≥ 1) : Nat.log2 n ≤ n ^ c := by
  have h1 : Nat.log2 n ≤ n := by
    by_cases h0 : n = 0
    · subst h0; simp
    · exact Nat.le_of_lt ((Nat.log2_lt h0).mpr Nat.lt_two_pow_self)
  have h2 : n ≤ n ^ c := by
    cases c with
    | zero => omega
    | succ c' =>
      by_cases hn : n = 0
      · subst hn; simp
      · have hpos : 1 ≤ n ^ c' := Nat.one_le_pow c' n (Nat.pos_of_ne_zero hn)
        calc n = n * 1 := (Nat.mul_one n).symm
          _ ≤ n * n ^ c' := Nat.mul_le_mul_left n hpos
          _ = n ^ (c' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  exact Nat.le_trans h1 h2

/-- Corollary 8.1: `PSPACE = NPSPACE`. -/
theorem pspace_eq_npspace (M : SpaceComplexityModel) (L : M.Lang) :
    PSPACE M L ↔ NPSPACE M L := by
  constructor
  · rintro ⟨c, hc, hd⟩
    exact ⟨c, hc, M.dspace_subset_nspace _ L hd⟩
  · rintro ⟨c, hc, hn⟩
    have hd : M.DSPACE (fun n => (n ^ c) ^ 2) L :=
      M.savitch_inclusion (fun n => n ^ c) L (fun n => log2_le_pow n c hc) hn
    have heq : (fun n : Nat => (n ^ c) ^ 2) = (fun n : Nat => n ^ (c * 2)) := by
      funext n
      rw [← Nat.pow_mul]
    rw [heq] at hd
    exact ⟨c * 2, by omega, hd⟩

#print axioms reachPow_zero_iff
#print axioms reachPow_succ_iff
#print axioms reachable_iff_reachWithin_pred
#print axioms reachable_iff_reachPow
#print axioms savitchRec_iff_reachPow
#print axioms pspace_eq_npspace

end ComplexityTheory.Savitch
