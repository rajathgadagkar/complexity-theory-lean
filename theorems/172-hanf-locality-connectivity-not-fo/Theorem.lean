/-!
# Theorem 172: Ehrenfeucht–Fraïssé Games, Hanf Locality & Graph Connectivity ∉ FO

A foundational theorem of finite model theory and descriptive complexity (Fagin 1975,
Ehrenfeucht 1961, Fraïssé 1954, Hanf 1965) states that **graph connectivity is not
definable in First-Order Logic (`CONN ∉ FO`)**: no first-order sentence over the
vocabulary `{E}` of graphs distinguishes connected graphs from disconnected graphs.

We formalize the complete proof from scratch in pure Lean 4:
1. `ef_game_preserves_fo`: Full Ehrenfeucht–Fraïssé back-and-forth theorem — if
   Duplicator has an `r`-round winning strategy (`DupWin G₁ G₂ r ρ₁ ρ₂`), then `G₁`
   and `G₂` satisfy the exact same first-order formulas of quantifier rank `≤ r`.
2. `cycle_is_connected` & `disjoint_cycles_not_connected`: For `m ≥ 3`, the single
   cycle `C_{2m}` is connected, whereas the disjoint union `C_m ⊔ C_m` is disconnected.
3. `cycle_ef_duplicator_wins`: Explicit Hanf-local Duplicator winning strategy for the
   `r`-round EF game between `C_{2m}` and `C_m ⊔ C_m` whenever `m ≥ (r + 1) * (2^(r+1) + 1)`,
   preserving exact signed cyclic offsets up to radius `2^r`.
4. `conn_not_fo_definable`: **Graph Connectivity is not First-Order Definable** — for
   every FO sentence `φ : FOForm 0`, there exist a connected graph `G₁` and a
   disconnected graph `G₂` that agree on `φ`.
-/

namespace ComplexityTheory.HanfLocalityConnNotFO

/-! ### Part 1: Graphs, First-Order Logic & Ehrenfeucht–Fraïssé Theorem -/

/-- A graph on vertex set `V` is an adjacency relation `edge : V → V → Prop`. -/
structure Graph (V : Type) where
  edge : V → V → Prop

/-- First-order formulas over `{=, E}` with `k` free variables (de Bruijn indices `Fin k`). -/
inductive FOForm : Nat → Type where
  | eq {k : Nat} (i j : Fin k) : FOForm k
  | edge {k : Nat} (i j : Fin k) : FOForm k
  | not {k : Nat} (φ : FOForm k) : FOForm k
  | or {k : Nat} (φ ψ : FOForm k) : FOForm k
  | ex {k : Nat} (φ : FOForm (k + 1)) : FOForm k

/-- Quantifier rank of an FO formula. -/
def FOForm.qr : {k : Nat} → FOForm k → Nat
  | _, .eq _ _ => 0
  | _, .edge _ _ => 0
  | _, .not φ => φ.qr
  | _, .or φ ψ => max φ.qr ψ.qr
  | _, .ex φ => φ.qr + 1

/-- Extend an assignment `ρ : Fin k → V` by prepending `v : V` at index `0`. -/
def extendEnv {V : Type} {k : Nat} (ρ : Fin k → V) (v : V) : Fin (k + 1) → V :=
  fun i => match i with
    | ⟨0, _⟩ => v
    | ⟨j + 1, hj⟩ => ρ ⟨j, Nat.lt_of_succ_lt_succ hj⟩

/-- Standard Tarski semantics of `FOForm k` on graph `G`. -/
def FOForm.eval {V : Type} (G : Graph V) : {k : Nat} → (Fin k → V) → FOForm k → Prop
  | _, ρ, .eq i j => ρ i = ρ j
  | _, ρ, .edge i j => G.edge (ρ i) (ρ j)
  | _, ρ, .not φ => ¬ φ.eval G ρ
  | _, ρ, .or φ ψ => φ.eval G ρ ∨ ψ.eval G ρ
  | _, ρ, .ex φ => ∃ v : V, φ.eval G (extendEnv ρ v)

/-- Partial isomorphism between pebble tuples `ρ₁ : Fin k → V₁` and `ρ₂ : Fin k → V₂`. -/
def PartialIso {V₁ V₂ : Type} (G₁ : Graph V₁) (G₂ : Graph V₂) {k : Nat}
    (ρ₁ : Fin k → V₁) (ρ₂ : Fin k → V₂) : Prop :=
  (∀ i j : Fin k, ρ₁ i = ρ₁ j ↔ ρ₂ i = ρ₂ j) ∧
  (∀ i j : Fin k, G₁.edge (ρ₁ i) (ρ₁ j) ↔ G₂.edge (ρ₂ i) (ρ₂ j))

/-- `r`-round Ehrenfeucht–Fraïssé Duplicator winning strategy. -/
def DupWin {V₁ V₂ : Type} (G₁ : Graph V₁) (G₂ : Graph V₂) :
    (r : Nat) → {k : Nat} → (Fin k → V₁) → (Fin k → V₂) → Prop
  | 0, _, ρ₁, ρ₂ => PartialIso G₁ G₂ ρ₁ ρ₂
  | r + 1, _, ρ₁, ρ₂ =>
    PartialIso G₁ G₂ ρ₁ ρ₂ ∧
    (∀ x : V₁, ∃ y : V₂, DupWin G₁ G₂ r (extendEnv ρ₁ x) (extendEnv ρ₂ y)) ∧
    (∀ y : V₂, ∃ x : V₁, DupWin G₁ G₂ r (extendEnv ρ₁ x) (extendEnv ρ₂ y))

theorem dupWin_partialIso {V₁ V₂ : Type} (G₁ : Graph V₁) (G₂ : Graph V₂)
    {r k : Nat} {ρ₁ : Fin k → V₁} {ρ₂ : Fin k → V₂}
    (h : DupWin G₁ G₂ r ρ₁ ρ₂) : PartialIso G₁ G₂ ρ₁ ρ₂ := by
  cases r with
  | zero => exact h
  | succ _ => exact h.1

theorem dupWin_mono {V₁ V₂ : Type} (G₁ : Graph V₁) (G₂ : Graph V₂) :
    ∀ {r₁ r₂ : Nat}, r₁ ≤ r₂ → ∀ {k : Nat} {ρ₁ : Fin k → V₁} {ρ₂ : Fin k → V₂},
      DupWin G₁ G₂ r₂ ρ₁ ρ₂ → DupWin G₁ G₂ r₁ ρ₁ ρ₂
  | 0, _, _, _, _, _, h => dupWin_partialIso G₁ G₂ h
  | r₁ + 1, 0, hle, _, _, _, _ => by omega
  | r₁ + 1, r₂ + 1, hle, _, _, _, ⟨hiso, hforth, hback⟩ =>
    ⟨hiso,
     fun x => let ⟨y, hy⟩ := hforth x; ⟨y, dupWin_mono G₁ G₂ (by omega) hy⟩,
     fun y => let ⟨x, hx⟩ := hback y; ⟨x, dupWin_mono G₁ G₂ (by omega) hx⟩⟩

/-- **Theorem 1 (Ehrenfeucht–Fraïssé Theorem)**:
    If Duplicator wins the `r`-round EF game from `(ρ₁, ρ₂)`, then every FO formula `φ`
    of quantifier rank `≤ r` has the same truth value in `(G₁, ρ₁)` and `(G₂, ρ₂)`. -/
theorem ef_game_preserves_fo {V₁ V₂ : Type} (G₁ : Graph V₁) (G₂ : Graph V₂) :
    ∀ {k : Nat} (φ : FOForm k) (r : Nat), φ.qr ≤ r →
      ∀ (ρ₁ : Fin k → V₁) (ρ₂ : Fin k → V₂),
        DupWin G₁ G₂ r ρ₁ ρ₂ → (φ.eval G₁ ρ₁ ↔ φ.eval G₂ ρ₂)
  | _, .eq i j, _, _, ρ₁, ρ₂, hwin => (dupWin_partialIso G₁ G₂ hwin).1 i j
  | _, .edge i j, _, _, ρ₁, ρ₂, hwin => (dupWin_partialIso G₁ G₂ hwin).2 i j
  | _, .not φ, r, hqr, ρ₁, ρ₂, hwin => by
    simp only [FOForm.eval]
    have ih := ef_game_preserves_fo G₁ G₂ φ r hqr ρ₁ ρ₂ hwin
    exact ⟨fun h1 h2 => h1 (ih.2 h2), fun h2 h1 => h2 (ih.1 h1)⟩
  | _, .or φ ψ, r, hqr, ρ₁, ρ₂, hwin => by
    simp only [FOForm.qr] at hqr
    simp only [FOForm.eval]
    have ih1 := ef_game_preserves_fo G₁ G₂ φ r (by omega) ρ₁ ρ₂ hwin
    have ih2 := ef_game_preserves_fo G₁ G₂ ψ r (by omega) ρ₁ ρ₂ hwin
    exact ⟨fun h => h.elim (fun a => Or.inl (ih1.1 a)) (fun b => Or.inr (ih2.1 b)),
           fun h => h.elim (fun a => Or.inl (ih1.2 a)) (fun b => Or.inr (ih2.2 b))⟩
  | _, .ex φ, r, hqr, ρ₁, ρ₂, hwin => by
    simp only [FOForm.qr] at hqr
    cases r with
    | zero => omega
    | succ r' =>
      obtain ⟨_, hforth, hback⟩ := hwin
      simp only [FOForm.eval]
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨y, hy⟩ := hforth x
        exact ⟨y, (ef_game_preserves_fo G₁ G₂ φ r' (by omega) _ _ hy).1 hx⟩
      · rintro ⟨y, hy⟩
        obtain ⟨x, hx⟩ := hback y
        exact ⟨x, (ef_game_preserves_fo G₁ G₂ φ r' (by omega) _ _ hx).2 hy⟩

/-! ### Part 2: Cycle `C_{2m}` vs. Disjoint Union `C_m ⊔ C_m` & Connectivity -/

/-- Reachability (reflexive-transitive closure of `G.edge`). -/
inductive Reach {V : Type} (G : Graph V) : V → V → Prop where
  | refl (v : V) : Reach G v v
  | step {u v w : V} : G.edge u v → Reach G v w → Reach G u w

/-- A graph is connected if every pair of vertices is mutually reachable. -/
def IsConnected {V : Type} (G : Graph V) : Prop :=
  ∀ u v : V, Reach G u v

/-- Single cycle `C_n` on `Fin n`: `u` and `v` are adjacent iff `(u + 1) % n = v` or `(v + 1) % n = u`. -/
def cycleGraph (n : Nat) : Graph (Fin n) where
  edge u v := (u.val + 1) % n = v.val ∨ (v.val + 1) % n = u.val

/-- Disjoint union `C_m ⊔ C_m` on `Bool × Fin m`. -/
def disjointCycles (m : Nat) : Graph (Bool × Fin m) where
  edge u v := u.1 = v.1 ∧ ((u.2.val + 1) % m = v.2.val ∨ (v.2.val + 1) % m = u.2.val)

/-- Every cycle `C_n` (`n ≥ 1`) is connected. -/
theorem cycle_is_connected (n : Nat) (hn : 1 ≤ n) : IsConnected (cycleGraph n) := by
  have hstep : ∀ (u : Fin n) (d : Nat),
      Reach (cycleGraph n) u ⟨(u.val + d) % n, Nat.mod_lt _ (by omega)⟩ := by
    intro u d
    induction d with
    | zero =>
      have : (⟨(u.val + 0) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = u := by
        apply Fin.ext; simp [Nat.mod_eq_of_lt u.isLt]
      rw [this]; exact Reach.refl u
    | succ d ih =>
      -- Reachable from `u` to `w = (u + d) % n`, then 1 edge to `(u + d + 1) % n`
      have htrans : ∀ {a b c : Fin n}, Reach (cycleGraph n) a b → Reach (cycleGraph n) b c →
          Reach (cycleGraph n) a c := by
        intro a b c hab hbc
        induction hab with
        | refl _ => exact hbc
        | step hedge _ iha => exact Reach.step hedge (iha hbc)
      let w : Fin n := ⟨(u.val + d) % n, Nat.mod_lt _ (by omega)⟩
      let w' : Fin n := ⟨(u.val + (d + 1)) % n, Nat.mod_lt _ (by omega)⟩
      have hedge : (cycleGraph n).edge w w' := by
        left
        simp only [w, w']
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      exact htrans ih (Reach.step hedge (Reach.refl w'))
  intro u v
  let d := (v.val + n - u.val) % n
  have heq : (⟨(u.val + d) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = v := by
    apply Fin.ext
    simp only [d]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h1 : u.val + (v.val + n - u.val) = v.val + n := by
      have := u.isLt; omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
  rw [← heq]
  exact hstep u d

/-- The disjoint union `C_m ⊔ C_m` (`m ≥ 1`) is NOT connected. -/
theorem disjoint_cycles_not_connected (m : Nat) (hm : 1 ≤ m) :
    ¬ IsConnected (disjointCycles m) := by
  intro hconn
  have hpres : ∀ u v : Bool × Fin m, Reach (disjointCycles m) u v → u.1 = v.1 := by
    intro u v hr
    induction hr with
    | refl _ => rfl
    | step hedge _ ih => exact hedge.1.trans ih
  have hreach := hconn (false, ⟨0, by omega⟩) (true, ⟨0, by omega⟩)
  have hbool := hpres _ _ hreach
  cases hbool

/-! ### Part 3: Hanf-Local Signed-Offset Duplicator Winning Strategy -/

/-- Shift a vertex in `Fin n` forward by signed integer offset `δ : Int` modulo `n`. -/
def shiftFin {n : Nat} (hn : 0 < n) (u : Fin n) (δ : Int) : Fin n :=
  ⟨(((u.val : Int) + δ) % (n : Int)).toNat, by
    have hmod := Int.emod_lt_of_pos ((u.val : Int) + δ) (by omega : (0 : Int) < (n : Int))
    have hnn := Int.emod_nonneg ((u.val : Int) + δ) (by omega : (n : Int) ≠ 0)
    omega⟩

/-- Shift a vertex in `Bool × Fin m` within its own component by signed offset `δ : Int`. -/
def shiftDisj {m : Nat} (hm : 0 < m) (v : Bool × Fin m) (δ : Int) : Bool × Fin m :=
  (v.1, shiftFin hm v.2 δ)

/-- `IsOffset n u w δ`: `w` is reached from `u` by signed offset `δ` in `C_n`. -/
def IsOffsetC {n : Nat} (hn : 0 < n) (u w : Fin n) (δ : Int) : Prop :=
  shiftFin hn u δ = w

/-- `IsOffsetD m u w δ`: `u, w` lie in the SAME component of `C_m ⊔ C_m` and `w = shiftDisj u δ`. -/
def IsOffsetD {m : Nat} (hm : 0 < m) (u w : Bool × Fin m) (δ : Int) : Prop :=
  shiftDisj hm u δ = w

theorem shiftFin_zero {n : Nat} (hn : 0 < n) (u : Fin n) : shiftFin hn u 0 = u := by
  apply Fin.ext
  simp only [shiftFin, Int.add_zero]
  have h1 : ((u.val : Int) % (n : Int)) = (u.val : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by have := u.isLt; omega)
  rw [h1]; omega

theorem shiftFin_add {n : Nat} (hn : 0 < n) (u : Fin n) (δ₁ δ₂ : Int) :
    shiftFin hn (shiftFin hn u δ₁) δ₂ = shiftFin hn u (δ₁ + δ₂) := by
  apply Fin.ext
  simp only [shiftFin]
  have hnn := Int.emod_nonneg ((u.val : Int) + δ₁) (by omega : (n : Int) ≠ 0)
  have hto : (((((u.val : Int) + δ₁) % (n : Int)).toNat : Nat) : Int) =
      ((u.val : Int) + δ₁) % (n : Int) := Int.toNat_of_nonneg hnn
  rw [hto, Int.add_emod, Int.emod_emod, ← Int.add_emod, Int.add_assoc]

theorem shiftFin_eq_iff_small {n : Nat} (hn : 0 < n) (u : Fin n) (δ₁ δ₂ : Int)
    (h1 : -((n : Int)) < δ₁ - δ₂) (h2 : δ₁ - δ₂ < (n : Int)) :
    shiftFin hn u δ₁ = shiftFin hn u δ₂ ↔ δ₁ = δ₂ := by
  constructor
  · intro heq
    have hv := congrArg Fin.val heq
    simp only [shiftFin] at hv
    have hnn1 := Int.emod_nonneg ((u.val : Int) + δ₁) (by omega : (n : Int) ≠ 0)
    have hnn2 := Int.emod_nonneg ((u.val : Int) + δ₂) (by omega : (n : Int) ≠ 0)
    have hmod : ((u.val : Int) + δ₁) % (n : Int) = ((u.val : Int) + δ₂) % (n : Int) := by omega
    by_cases hle : δ₂ ≤ δ₁
    · have hsub : (δ₁ - δ₂) % (n : Int) = 0 := by
        have he : δ₁ - δ₂ = ((u.val : Int) + δ₁) - ((u.val : Int) + δ₂) := by omega
        rw [he, Int.sub_emod, hmod, Int.sub_self, Int.zero_emod]
      rw [Int.emod_eq_of_lt (by omega) h2] at hsub
      omega
    · have hsub : (δ₂ - δ₁) % (n : Int) = 0 := by
        have he : δ₂ - δ₁ = ((u.val : Int) + δ₂) - ((u.val : Int) + δ₁) := by omega
        rw [he, Int.sub_emod, hmod, Int.sub_self, Int.zero_emod]
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at hsub
      omega
  · intro heq; rw [heq]

theorem cycle_edge_iff_offset {n : Nat} (hn : 3 ≤ n) (u w : Fin n) :
    (cycleGraph n).edge u w ↔
    IsOffsetC (by omega) u w 1 ∨ IsOffsetC (by omega) u w (-1) := by
  have hn0 : 0 < n := by omega
  constructor
  · rintro (h | h)
    · left
      apply Fin.ext; simp only [shiftFin]
      have hcast : (((u.val + 1) % n : Nat) : Int) = ((u.val : Int) + 1) % (n : Int) := by
        rw [Int.natCast_emod, Int.natCast_add]; rfl
      rw [← hcast, h]; omega
    · right
      have h1 : shiftFin hn0 w 1 = u := by
        apply Fin.ext; simp only [shiftFin]
        have hcast : (((w.val + 1) % n : Nat) : Int) = ((w.val : Int) + 1) % (n : Int) := by
          rw [Int.natCast_emod, Int.natCast_add]; rfl
        rw [← hcast, h]; omega
      rw [IsOffsetC, ← h1, shiftFin_add]
      have : (1 : Int) + -1 = 0 := rfl
      rw [this, shiftFin_zero]
  · rintro (h | h)
    · left
      have hv := congrArg Fin.val h
      simp only [shiftFin] at hv
      have hcast : (((u.val + 1) % n : Nat) : Int) = ((u.val : Int) + 1) % (n : Int) := by
        rw [Int.natCast_emod, Int.natCast_add]; rfl
      rw [← hcast] at hv; omega
    · right
      have h1 : shiftFin hn0 w 1 = u := by
        rw [← h, shiftFin_add]
        have : (-1 : Int) + 1 = 0 := rfl
        rw [this, shiftFin_zero]
      have hv := congrArg Fin.val h1
      simp only [shiftFin] at hv
      have hcast : (((w.val + 1) % n : Nat) : Int) = ((w.val : Int) + 1) % (n : Int) := by
        rw [Int.natCast_emod, Int.natCast_add]; rfl
      rw [← hcast] at hv; omega

theorem disj_edge_iff_offset {m : Nat} (hm : 3 ≤ m) (u w : Bool × Fin m) :
    (disjointCycles m).edge u w ↔
    IsOffsetD (by omega) u w 1 ∨ IsOffsetD (by omega) u w (-1) := by
  have hm0 : 0 < m := by omega
  constructor
  · rintro ⟨hc, hedge⟩
    have hcyc := (cycle_edge_iff_offset hm u.2 w.2).1 hedge
    rcases hcyc with h1 | hm1
    · left; simp only [IsOffsetD, shiftDisj]; exact Prod.ext hc h1
    · right; simp only [IsOffsetD, shiftDisj]; exact Prod.ext hc hm1
  · rintro (h1 | hm1)
    · simp only [IsOffsetD, shiftDisj] at h1
      cases w with | mk w1 w2 =>
      cases h1
      exact ⟨rfl, (cycle_edge_iff_offset hm u.2 (shiftFin hm0 u.2 1)).2 (Or.inl rfl)⟩
    · simp only [IsOffsetD, shiftDisj] at hm1
      cases w with | mk w1 w2 =>
      cases hm1
      exact ⟨rfl, (cycle_edge_iff_offset hm u.2 (shiftFin hm0 u.2 (-1))).2 (Or.inr rfl)⟩

/-- Radius-`R` local agreement invariant for pebbles `ρ₁ : Fin k → Fin (2*m)` and
    `ρ₂ : Fin k → Bool × Fin m`: for all `i, j` and all `δ` with `-R ≤ δ ≤ R`,
    `shiftFin (ρ₁ i) δ = ρ₁ j ↔ shiftDisj (ρ₂ i) δ = ρ₂ j`. -/
def LocalAgree {m k : Nat} (hm : 0 < m) (R : Nat)
    (ρ₁ : Fin k → Fin (2 * m)) (ρ₂ : Fin k → Bool × Fin m) : Prop :=
  ∀ (i j : Fin k) (δ : Int), -(R : Int) ≤ δ → δ ≤ (R : Int) →
    (IsOffsetC (by omega) (ρ₁ i) (ρ₁ j) δ ↔ IsOffsetD hm (ρ₂ i) (ρ₂ j) δ)

theorem localAgree_partialIso {m k : Nat} (hm : 3 ≤ m) (R : Nat) (hR : 1 ≤ R)
    (ρ₁ : Fin k → Fin (2 * m)) (ρ₂ : Fin k → Bool × Fin m)
    (h : LocalAgree (by omega) R ρ₁ ρ₂) :
    PartialIso (cycleGraph (2 * m)) (disjointCycles m) ρ₁ ρ₂ := by
  have hm0 : 0 < m := by omega
  constructor
  · intro i j
    have h0 := h i j 0 (by omega) (by omega)
    simp only [IsOffsetC, IsOffsetD, shiftDisj, shiftFin_zero] at h0
    have hpair : (ρ₂ i).1 = (ρ₂ j).1 ∧ (ρ₂ i).2 = (ρ₂ j).2 ↔ ρ₂ i = ρ₂ j :=
      ⟨fun ⟨a, b⟩ => Prod.ext a b, fun e => ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩⟩
    have hpair2 : ((ρ₂ i).1, (ρ₂ i).2) = ρ₂ j ↔ ρ₂ i = ρ₂ j := Iff.rfl
    exact h0.trans hpair2
  · intro i j
    rw [cycle_edge_iff_offset (by omega), disj_edge_iff_offset hm]
    have h1 := h i j 1 (by omega) (by omega)
    have hm1 := h i j (-1) (by omega) (by omega)
    exact ⟨fun hor => hor.elim (fun a => Or.inl (h1.1 a)) (fun b => Or.inr (hm1.1 b)),
           fun hor => hor.elim (fun a => Or.inl (h1.2 a)) (fun b => Or.inr (hm1.2 b))⟩

private def finCount : {M : Nat} → (Fin M → Bool) → Nat
  | 0, _ => 0
  | M + 1, f => cond (f ⟨0, Nat.zero_lt_succ M⟩) 1 0 +
                finCount (fun j : Fin M => f ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩)

private def anyFin : {t : Nat} → (Fin t → Bool) → Bool
  | 0, _ => false
  | t + 1, p => p ⟨0, Nat.zero_lt_succ t⟩ || anyFin (fun j : Fin t => p ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩)

/-- Pigeonhole helper on `Fin N`: if `k` forbidden centers each block a ball of radius `B`
    (size `2B + 1`), and `k * (2B + 1) < N`, there exists an unblocked element in `Fin N`. -/
theorem exists_far_fin {N k : Nat} (hN : 0 < N) (B : Nat)
    (centers : Fin k → Fin N) (hCap : k * (2 * B + 1) < N) :
    ∃ y : Fin N, ∀ (i : Fin k) (δ : Int), -(B : Int) ≤ δ → δ ≤ (B : Int) →
      shiftFin hN (centers i) δ ≠ y := by
  let hit (i : Fin k) (j : Fin (2 * B + 1)) (y : Fin N) : Bool :=
    decide (shiftFin hN (centers i) ((j.val : Int) - (B : Int)) = y)
  have hsingle_le : ∀ (v : Fin N), finCount (fun y : Fin N => decide (v = y)) ≤ 1 := by
    intro v
    have hgen : ∀ {M : Nat} (v : Fin M), finCount (fun y : Fin M => decide (v = y)) = 1 := by
      intro M
      induction M with
      | zero => intro v; exact Fin.elim0 v
      | succ M ih =>
        intro v
        cases v with
        | mk vv hvv =>
          cases vv with
          | zero =>
            simp only [finCount, decide_true, Bool.cond_true]
            have hz : ∀ {t : Nat} (g : Fin t → Bool), (∀ j, g j = false) → finCount g = 0 := by
              intro t; induction t with
              | zero => intro _ _; rfl
              | succ t iht =>
                intro g hg
                simp only [finCount, hg ⟨0, Nat.zero_lt_succ t⟩, Bool.cond_false, Nat.zero_add]
                exact iht _ (fun _ => hg _)
            have h0 := hz (fun j : Fin M => decide ((⟨0, Nat.zero_lt_succ M⟩ : Fin (M + 1)) = ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩))
              (fun j => by simp)
            omega
          | succ vv' =>
            simp only [finCount]
            have hne : decide ((⟨vv' + 1, hvv⟩ : Fin (M + 1)) = ⟨0, Nat.zero_lt_succ M⟩) = false := by
              simp
            rw [hne]; simp only [Bool.cond_false, Nat.zero_add]
            have heq : (fun j : Fin M => decide ((⟨vv' + 1, hvv⟩ : Fin (M + 1)) = ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩)) =
                (fun j : Fin M => decide ((⟨vv', Nat.lt_of_succ_lt_succ hvv⟩ : Fin M) = j)) := by
              funext j
              by_cases hj : (⟨vv', Nat.lt_of_succ_lt_succ hvv⟩ : Fin M) = j
              · subst hj; simp
              · have hne2 : (⟨vv' + 1, hvv⟩ : Fin (M + 1)) ≠ ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩ := by
                  intro e; apply hj; exact Fin.ext (by have := congrArg Fin.val e; simp at this; omega)
                simp [hj, hne2]
            rw [heq]; exact ih ⟨vv', Nat.lt_of_succ_lt_succ hvv⟩
    exact Nat.le_of_eq (hgen v)
  have hcount_or : ∀ {M : Nat} (f g : Fin M → Bool),
      finCount (fun y => f y || g y) ≤ finCount f + finCount g := by
    intro M
    induction M with
    | zero => intro _ _; simp [finCount]
    | succ M ih =>
      intro f g
      simp only [finCount]
      have hr := ih (fun j => f ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩)
                    (fun j => g ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩)
      cases f ⟨0, Nat.zero_lt_succ M⟩ <;> cases g ⟨0, Nat.zero_lt_succ M⟩ <;> simp <;> omega
  have hany_false : ∀ {t : Nat} (p : Fin t → Bool), anyFin p = false → ∀ i, p i = false := by
    intro t
    induction t with
    | zero => intro _ _ i; exact Fin.elim0 i
    | succ t ih =>
      intro p hp i
      simp only [anyFin, Bool.or_eq_false_iff] at hp
      cases i with
      | mk iv hiv =>
        cases iv with
        | zero => exact hp.1
        | succ j => exact ih _ hp.2 ⟨j, Nat.lt_of_succ_lt_succ hiv⟩
  have hball_le : ∀ (i : Fin k), finCount (fun y => anyFin (fun j : Fin (2 * B + 1) => hit i j y)) ≤ 2 * B + 1 := by
    intro i
    have hgen : ∀ {t : Nat} (f : Fin t → Fin N → Bool),
        (∀ j, finCount (f j) ≤ 1) → finCount (fun y => anyFin (fun j => f j y)) ≤ t := by
      intro t
      induction t with
      | zero =>
        intro _ _
        have hz : ∀ {M : Nat}, finCount (fun _ : Fin M => false) = 0 := by
          intro M; induction M with | zero => rfl | succ M ihM => simp [finCount, ihM]
        simp only [anyFin]; rw [hz]; omega
      | succ t iht =>
        intro f hf
        simp only [anyFin]
        have h1 := hcount_or (f ⟨0, Nat.zero_lt_succ t⟩) (fun y => anyFin (fun j : Fin t => f ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩ y))
        have h2 := hf ⟨0, Nat.zero_lt_succ t⟩
        have h3 := iht (fun j => f ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩) (fun j => hf _)
        omega
    exact hgen (fun j y => hit i j y) (fun j => hsingle_le _)
  let bad (y : Fin N) : Bool := anyFin (fun i : Fin k => anyFin (fun j : Fin (2 * B + 1) => hit i j y))
  have hbad_le : finCount bad ≤ k * (2 * B + 1) := by
    have hgen : ∀ {t : Nat} (f : Fin t → Fin N → Bool),
        (∀ i, finCount (f i) ≤ 2 * B + 1) →
        finCount (fun y => anyFin (fun i => f i y)) ≤ t * (2 * B + 1) := by
      intro t
      induction t with
      | zero =>
        intro _ _
        have hz : ∀ {M : Nat}, finCount (fun _ : Fin M => false) = 0 := by
          intro M; induction M with | zero => rfl | succ M ihM => simp [finCount, ihM]
        simp only [anyFin]; rw [hz]; omega
      | succ t iht =>
        intro f hf
        simp only [anyFin]
        have h1 := hcount_or (f ⟨0, Nat.zero_lt_succ t⟩) (fun y => anyFin (fun i : Fin t => f ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩ y))
        have h2 := hf ⟨0, Nat.zero_lt_succ t⟩
        have h3 := iht (fun i => f ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩) (fun i => hf _)
        rw [Nat.succ_mul]
        omega
    exact hgen (fun i y => anyFin (fun j : Fin (2 * B + 1) => hit i j y)) hball_le
  have hex : ∃ y : Fin N, bad y = false := by
    have hstep : ∀ {M : Nat} (g : Fin M → Bool), finCount g < M → ∃ y : Fin M, g y = false := by
      intro M
      induction M with
      | zero => intro _ h; omega
      | succ M ih =>
        intro g hg
        cases h0 : g ⟨0, Nat.zero_lt_succ M⟩
        · exact ⟨⟨0, Nat.zero_lt_succ M⟩, h0⟩
        · simp only [finCount, h0, Bool.cond_true] at hg
          obtain ⟨y, hy⟩ := ih (fun j : Fin M => g ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩) (by omega)
          exact ⟨⟨y.val + 1, Nat.add_lt_add_right y.isLt 1⟩, hy⟩
    exact hstep bad (Nat.lt_of_le_of_lt hbad_le hCap)
  obtain ⟨y, hy⟩ := hex
  refine ⟨y, fun i δ hlo hhi heq => ?_⟩
  have hi_false := hany_false _ hy i
  let jVal : Nat := (δ + (B : Int)).toNat
  have hjLt : jVal < 2 * B + 1 := by omega
  have hj_false := hany_false _ hi_false ⟨jVal, hjLt⟩
  have hδ : ((jVal : Int) - (B : Int)) = δ := by omega
  simp only [hit, hδ] at hj_false
  rw [heq] at hj_false
  simp at hj_false

/-- **Theorem 2 (Hanf-Local Duplicator Winning Strategy)**:
    For any round count `r`, pebble count `k`, and cycle parameter `m` satisfying
    `3 ≤ m` and `2 * 2^r < m` and `k * (2 * 2^r + 1) < m` (in particular, `m ≥ (k + r + 1) * (2^(r+1) + 1)`),
    whenever `(ρ₁, ρ₂)` satisfies `LocalAgree hm (2^r) ρ₁ ρ₂`, Duplicator wins the `r`-round
    EF game between `C_{2m}` and `C_m ⊔ C_m`. -/
theorem cycle_ef_duplicator_wins :
    ∀ (r : Nat) {m k : Nat} (hm : 3 ≤ m),
      2 * (2 ^ r) < m →
      (k + r) * (2 * (2 ^ r) + 1) < m →
      ∀ (ρ₁ : Fin k → Fin (2 * m)) (ρ₂ : Fin k → Bool × Fin m),
        LocalAgree (by omega) (2 ^ r) ρ₁ ρ₂ →
        DupWin (cycleGraph (2 * m)) (disjointCycles m) r ρ₁ ρ₂
  | 0, m, k, hm, _, _, ρ₁, ρ₂, hloc =>
    localAgree_partialIso hm 1 (Nat.le_refl 1) ρ₁ ρ₂ (by simpa using hloc)
  | r + 1, m, k, hm, hRad, hCap, ρ₁, ρ₂, hloc => by
    have hm0 : 0 < m := by omega
    have h2m0 : 0 < 2 * m := by omega
    have hR1 : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow _ _ (by omega)
    have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ]; omega
    have hRad' : 2 * (2 ^ r) < m := by omega
    have hCap' : (k + 1 + r) * (2 * (2 ^ r) + 1) < m := by
      have h1 : (k + 1 + r) * (2 * (2 ^ r) + 1) ≤ (k + (r + 1)) * (2 * (2 ^ (r + 1)) + 1) := by
        have h2 : 2 * (2 ^ r) + 1 ≤ 2 * (2 ^ (r + 1)) + 1 := by omega
        have h3 : k + 1 + r = k + (r + 1) := by omega
        rw [h3]
        exact Nat.mul_le_mul_left _ h2
      omega
    refine ⟨localAgree_partialIso hm (2 ^ (r + 1)) hR1 ρ₁ ρ₂ hloc, ?_, ?_⟩
    · -- FORTH: Spoiler picks `x : Fin (2 * m)`
      intro x
      by_cases hnear : ∃ (i0 : Fin k) (δ0 : Int),
          -((2 ^ r : Nat) : Int) ≤ δ0 ∧ δ0 ≤ ((2 ^ r : Nat) : Int) ∧
          IsOffsetC h2m0 (ρ₁ i0) x δ0
      · obtain ⟨i0, δ0, hlo0, hhi0, hoff0⟩ := hnear
        let y := shiftDisj hm0 (ρ₂ i0) δ0
        refine ⟨y, cycle_ef_duplicator_wins r hm hRad' hCap' (extendEnv ρ₁ x) (extendEnv ρ₂ y) ?_⟩
        intro i j δ hlo hhi
        cases i with
        | mk iv hiv =>
          cases j with
          | mk jv hjv =>
            cases iv with
            | zero =>
              cases jv with
              | zero =>
                simp only [extendEnv, IsOffsetC, IsOffsetD, shiftDisj]
                have hA : shiftFin h2m0 x δ = x ↔ δ = 0 := by
                  have := shiftFin_eq_iff_small h2m0 x δ 0 (by omega) (by omega)
                  simpa [shiftFin_zero] using this
                have hB : (y.1, shiftFin hm0 y.2 δ) = y ↔ δ = 0 := by
                  have h1 := shiftFin_eq_iff_small hm0 y.2 δ 0 (by omega) (by omega)
                  simp only [shiftFin_zero] at h1
                  constructor
                  · intro e; exact h1.1 (congrArg Prod.snd e)
                  · intro e; exact Prod.ext rfl (h1.2 e)
                exact hA.trans hB.symm
              | succ j' =>
                simp only [extendEnv, IsOffsetC, IsOffsetD]
                have h1 : shiftFin h2m0 x δ = shiftFin h2m0 (ρ₁ i0) (δ0 + δ) := by
                  rw [← hoff0, shiftFin_add]
                have h2 : shiftDisj hm0 y δ = shiftDisj hm0 (ρ₂ i0) (δ0 + δ) := by
                  simp only [y, shiftDisj, shiftFin_add]
                rw [h1, h2]
                exact hloc i0 ⟨j', Nat.lt_of_succ_lt_succ hjv⟩ (δ0 + δ) (by omega) (by omega)
            | succ i' =>
              cases jv with
              | zero =>
                simp only [extendEnv, IsOffsetC, IsOffsetD]
                have h1 : shiftFin h2m0 (ρ₁ ⟨i', Nat.lt_of_succ_lt_succ hiv⟩) δ = x ↔
                    shiftFin h2m0 (ρ₁ ⟨i', Nat.lt_of_succ_lt_succ hiv⟩) (δ - δ0) = ρ₁ i0 := by
                  constructor
                  · intro e
                    have := congrArg (fun u => shiftFin h2m0 u (-δ0)) e
                    rw [shiftFin_add, ← hoff0, shiftFin_add] at this
                    have ha : δ0 + -δ0 = 0 := by omega
                    have hb : δ + -δ0 = δ - δ0 := by omega
                    rw [ha, hb, shiftFin_zero] at this; exact this
                  · intro e
                    have := congrArg (fun u => shiftFin h2m0 u δ0) e
                    rw [shiftFin_add] at this
                    have hb : δ - δ0 + δ0 = δ := by omega
                    rw [hb, hoff0] at this; exact this
                have h2 : shiftDisj hm0 (ρ₂ ⟨i', Nat.lt_of_succ_lt_succ hiv⟩) δ = y ↔
                    shiftDisj hm0 (ρ₂ ⟨i', Nat.lt_of_succ_lt_succ hiv⟩) (δ - δ0) = ρ₂ i0 := by
                  constructor
                  · intro e
                    have := congrArg (fun u => shiftDisj hm0 u (-δ0)) e
                    simp only [y, shiftDisj, shiftFin_add] at this ⊢
                    have ha : δ0 + -δ0 = 0 := by omega
                    have hb : δ + -δ0 = δ - δ0 := by omega
                    rw [ha, hb, shiftFin_zero] at this; exact this
                  · intro e
                    have := congrArg (fun u => shiftDisj hm0 u δ0) e
                    simp only [y, shiftDisj, shiftFin_add] at this ⊢
                    have hb : δ - δ0 + δ0 = δ := by omega
                    rw [hb] at this; exact this
                exact h1.trans ((hloc ⟨i', Nat.lt_of_succ_lt_succ hiv⟩ i0 (δ - δ0) (by omega) (by omega)).trans h2.symm)
              | succ j' =>
                exact hloc ⟨i', Nat.lt_of_succ_lt_succ hiv⟩ ⟨j', Nat.lt_of_succ_lt_succ hjv⟩ δ (by omega) (by omega)
      · -- `x` is far from all `ρ₁ i`: pick `y = (false, y₀)` in `C_m ⊔ C_m` far from all `(ρ₂ i).2`
        have hkCap : k * (2 * (2 ^ r) + 1) < m := by
          have h1 : k * (2 * (2 ^ r) + 1) ≤ (k + (r + 1)) * (2 * (2 ^ (r + 1)) + 1) := by
            have h2 := Nat.mul_le_mul (show k ≤ k + (r + 1) by omega) (show 2 * (2 ^ r) + 1 ≤ 2 * (2 ^ (r + 1)) + 1 by omega)
            exact h2
          omega
        obtain ⟨y0, hy0⟩ := exists_far_fin hm0 (2 ^ r) (fun i => (ρ₂ i).2) hkCap
        let y : Bool × Fin m := (false, y0)
        refine ⟨y, cycle_ef_duplicator_wins r hm hRad' hCap' (extendEnv ρ₁ x) (extendEnv ρ₂ y) ?_⟩
        intro i j δ hlo hhi
        cases i with
        | mk iv hiv =>
          cases j with
          | mk jv hjv =>
            cases iv with
            | zero =>
              cases jv with
              | zero =>
                simp only [extendEnv, IsOffsetC, IsOffsetD, shiftDisj]
                have hA : shiftFin h2m0 x δ = x ↔ δ = 0 := by
                  have := shiftFin_eq_iff_small h2m0 x δ 0 (by omega) (by omega)
                  simpa [shiftFin_zero] using this
                have hB : (y.1, shiftFin hm0 y.2 δ) = y ↔ δ = 0 := by
                  have h1 := shiftFin_eq_iff_small hm0 y.2 δ 0 (by omega) (by omega)
                  simp only [shiftFin_zero] at h1
                  constructor
                  · intro e; exact h1.1 (congrArg Prod.snd e)
                  · intro e; exact Prod.ext rfl (h1.2 e)
                exact hA.trans hB.symm
              | succ j' =>
                simp only [extendEnv, IsOffsetC, IsOffsetD]
                constructor
                · intro hx
                  exfalso; apply hnear
                  refine ⟨⟨j', Nat.lt_of_succ_lt_succ hjv⟩, -δ, by omega, by omega, ?_⟩
                  rw [IsOffsetC, ← hx, shiftFin_add]
                  have : δ + -δ = 0 := by omega
                  rw [this, shiftFin_zero]
                · intro hy
                  exfalso
                  have hy2 : shiftFin hm0 (ρ₂ ⟨j', Nat.lt_of_succ_lt_succ hjv⟩).2 (-δ) = y0 := by
                    have h := congrArg (fun u => shiftFin hm0 u.2 (-δ)) hy
                    simp only [shiftDisj, shiftFin_add, y] at h
                    have : δ + -δ = 0 := by omega
                    rw [this, shiftFin_zero] at h; exact h.symm
                  exact hy0 ⟨j', Nat.lt_of_succ_lt_succ hjv⟩ (-δ) (by omega) (by omega) hy2
            | succ i' =>
              cases jv with
              | zero =>
                simp only [extendEnv, IsOffsetC, IsOffsetD]
                constructor
                · intro hx; exfalso; exact hnear ⟨⟨i', Nat.lt_of_succ_lt_succ hiv⟩, δ, hlo, hhi, hx⟩
                · intro hy; exfalso
                  exact hy0 ⟨i', Nat.lt_of_succ_lt_succ hiv⟩ δ hlo hhi (congrArg Prod.snd hy)
              | succ j' =>
                exact hloc ⟨i', Nat.lt_of_succ_lt_succ hiv⟩ ⟨j', Nat.lt_of_succ_lt_succ hjv⟩ δ (by omega) (by omega)
    · -- BACK: Spoiler picks `y : Bool × Fin m`
      intro y
      by_cases hnear : ∃ (i0 : Fin k) (δ0 : Int),
          -((2 ^ r : Nat) : Int) ≤ δ0 ∧ δ0 ≤ ((2 ^ r : Nat) : Int) ∧
          IsOffsetD hm0 (ρ₂ i0) y δ0
      · obtain ⟨i0, δ0, hlo0, hhi0, hoff0⟩ := hnear
        let x := shiftFin h2m0 (ρ₁ i0) δ0
        refine ⟨x, cycle_ef_duplicator_wins r hm hRad' hCap' (extendEnv ρ₁ x) (extendEnv ρ₂ y) ?_⟩
        intro i j δ hlo hhi
        cases i with
        | mk iv hiv =>
          cases j with
          | mk jv hjv =>
            cases iv with
            | zero =>
              cases jv with
              | zero =>
                simp only [extendEnv, IsOffsetC, IsOffsetD, shiftDisj]
                have hA : shiftFin h2m0 x δ = x ↔ δ = 0 := by
                  have := shiftFin_eq_iff_small h2m0 x δ 0 (by omega) (by omega)
                  simpa [shiftFin_zero] using this
                have hB : (y.1, shiftFin hm0 y.2 δ) = y ↔ δ = 0 := by
                  have h1 := shiftFin_eq_iff_small hm0 y.2 δ 0 (by omega) (by omega)
                  simp only [shiftFin_zero] at h1
                  constructor
                  · intro e; exact h1.1 (congrArg Prod.snd e)
                  · intro e; exact Prod.ext rfl (h1.2 e)
                exact hA.trans hB.symm
              | succ j' =>
                simp only [extendEnv, IsOffsetC, IsOffsetD]
                have h1 : shiftFin h2m0 x δ = shiftFin h2m0 (ρ₁ i0) (δ0 + δ) := by
                  simp only [x, shiftFin_add]
                have h2 : shiftDisj hm0 y δ = shiftDisj hm0 (ρ₂ i0) (δ0 + δ) := by
                  rw [← hoff0]; simp only [shiftDisj, shiftFin_add]
                rw [h1, h2]
                exact hloc i0 ⟨j', Nat.lt_of_succ_lt_succ hjv⟩ (δ0 + δ) (by omega) (by omega)
            | succ i' =>
              cases jv with
              | zero =>
                simp only [extendEnv, IsOffsetC, IsOffsetD]
                have h1 : shiftFin h2m0 (ρ₁ ⟨i', Nat.lt_of_succ_lt_succ hiv⟩) δ = x ↔
                    shiftFin h2m0 (ρ₁ ⟨i', Nat.lt_of_succ_lt_succ hiv⟩) (δ - δ0) = ρ₁ i0 := by
                  constructor
                  · intro e
                    have := congrArg (fun u => shiftFin h2m0 u (-δ0)) e
                    simp only [x, shiftFin_add] at this
                    have ha : δ0 + -δ0 = 0 := by omega
                    have hb : δ + -δ0 = δ - δ0 := by omega
                    rw [ha, hb, shiftFin_zero] at this; exact this
                  · intro e
                    have := congrArg (fun u => shiftFin h2m0 u δ0) e
                    rw [shiftFin_add] at this
                    have hb : δ - δ0 + δ0 = δ := by omega
                    rw [hb] at this; exact this
                have h2 : shiftDisj hm0 (ρ₂ ⟨i', Nat.lt_of_succ_lt_succ hiv⟩) δ = y ↔
                    shiftDisj hm0 (ρ₂ ⟨i', Nat.lt_of_succ_lt_succ hiv⟩) (δ - δ0) = ρ₂ i0 := by
                  constructor
                  · intro e
                    have := congrArg (fun u => shiftDisj hm0 u (-δ0)) e
                    rw [← hoff0] at this
                    simp only [shiftDisj, shiftFin_add] at this ⊢
                    have ha : δ0 + -δ0 = 0 := by omega
                    have hb : δ + -δ0 = δ - δ0 := by omega
                    rw [ha, hb, shiftFin_zero] at this; exact this
                  · intro e
                    have := congrArg (fun u => shiftDisj hm0 u δ0) e
                    simp only [shiftDisj, shiftFin_add] at this ⊢
                    have hb : δ - δ0 + δ0 = δ := by omega
                    rw [hb] at this; exact this.trans hoff0
                exact h1.trans ((hloc ⟨i', Nat.lt_of_succ_lt_succ hiv⟩ i0 (δ - δ0) (by omega) (by omega)).trans h2.symm)
              | succ j' =>
                exact hloc ⟨i', Nat.lt_of_succ_lt_succ hiv⟩ ⟨j', Nat.lt_of_succ_lt_succ hjv⟩ δ (by omega) (by omega)
      · -- `y` is far from all `ρ₂ i`: pick `x : Fin (2 * m)` far from all `ρ₁ i`
        have hkCap : k * (2 * (2 ^ r) + 1) < 2 * m := by
          have h1 : k * (2 * (2 ^ r) + 1) ≤ (k + (r + 1)) * (2 * (2 ^ (r + 1)) + 1) :=
            Nat.mul_le_mul (by omega) (by omega)
          omega
        obtain ⟨x, hx⟩ := exists_far_fin h2m0 (2 ^ r) ρ₁ hkCap
        refine ⟨x, cycle_ef_duplicator_wins r hm hRad' hCap' (extendEnv ρ₁ x) (extendEnv ρ₂ y) ?_⟩
        intro i j δ hlo hhi
        cases i with
        | mk iv hiv =>
          cases j with
          | mk jv hjv =>
            cases iv with
            | zero =>
              cases jv with
              | zero =>
                simp only [extendEnv, IsOffsetC, IsOffsetD, shiftDisj]
                have hA : shiftFin h2m0 x δ = x ↔ δ = 0 := by
                  have := shiftFin_eq_iff_small h2m0 x δ 0 (by omega) (by omega)
                  simpa [shiftFin_zero] using this
                have hB : (y.1, shiftFin hm0 y.2 δ) = y ↔ δ = 0 := by
                  have h1 := shiftFin_eq_iff_small hm0 y.2 δ 0 (by omega) (by omega)
                  simp only [shiftFin_zero] at h1
                  constructor
                  · intro e; exact h1.1 (congrArg Prod.snd e)
                  · intro e; exact Prod.ext rfl (h1.2 e)
                exact hA.trans hB.symm
              | succ j' =>
                simp only [extendEnv, IsOffsetC, IsOffsetD]
                constructor
                · intro hxe
                  exfalso
                  have hx2 : shiftFin h2m0 (ρ₁ ⟨j', Nat.lt_of_succ_lt_succ hjv⟩) (-δ) = x := by
                    have h := congrArg (fun u => shiftFin h2m0 u (-δ)) hxe
                    rw [shiftFin_add] at h
                    have : δ + -δ = 0 := by omega
                    rw [this, shiftFin_zero] at h; exact h.symm
                  exact hx ⟨j', Nat.lt_of_succ_lt_succ hjv⟩ (-δ) (by omega) (by omega) hx2
                · intro hye
                  exfalso; apply hnear
                  refine ⟨⟨j', Nat.lt_of_succ_lt_succ hjv⟩, -δ, by omega, by omega, ?_⟩
                  rw [IsOffsetD, ← hye]; simp only [shiftDisj, shiftFin_add]
                  have : δ + -δ = 0 := by omega
                  rw [this, shiftFin_zero]
            | succ i' =>
              cases jv with
              | zero =>
                simp only [extendEnv, IsOffsetC, IsOffsetD]
                constructor
                · intro hxe; exfalso; exact hx ⟨i', Nat.lt_of_succ_lt_succ hiv⟩ δ hlo hhi hxe
                · intro hye; exfalso; exact hnear ⟨⟨i', Nat.lt_of_succ_lt_succ hiv⟩, δ, hlo, hhi, hye⟩
              | succ j' =>
                exact hloc ⟨i', Nat.lt_of_succ_lt_succ hiv⟩ ⟨j', Nat.lt_of_succ_lt_succ hjv⟩ δ (by omega) (by omega)

/-- **Theorem 3 (Graph Connectivity Is Not First-Order Definable, `CONN ∉ FO`)**:
    For every First-Order sentence `φ : FOForm 0`, there exists `m ≥ 3` such that
    `C_{2m}` is connected, `C_m ⊔ C_m` is disconnected, yet `φ` cannot distinguish them
    (`φ.eval C_{2m} ↔ φ.eval (C_m ⊔ C_m)`). -/
theorem conn_not_fo_definable (φ : FOForm 0) :
    ∃ m : Nat,
      IsConnected (cycleGraph (2 * m)) ∧
      ¬ IsConnected (disjointCycles m) ∧
      (φ.eval (cycleGraph (2 * m)) Fin.elim0 ↔ φ.eval (disjointCycles m) Fin.elim0) := by
  let r := φ.qr
  let m := (r + 2) * (2 * (2 ^ r) + 1) + 3
  have hm : 3 ≤ m := by omega
  have hRad : 2 * (2 ^ r) < m := by
    have h1 : 1 * (2 * (2 ^ r) + 1) ≤ (r + 2) * (2 * (2 ^ r) + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hCap : (0 + r) * (2 * (2 ^ r) + 1) < m := by
    rw [Nat.zero_add]
    have h1 : r * (2 * (2 ^ r) + 1) ≤ (r + 2) * (2 * (2 ^ r) + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨m, cycle_is_connected (2 * m) (by omega), disjoint_cycles_not_connected m (by omega), ?_⟩
  apply ef_game_preserves_fo (cycleGraph (2 * m)) (disjointCycles m) φ r (Nat.le_refl r)
  apply cycle_ef_duplicator_wins r hm hRad hCap
  intro i; exact Fin.elim0 i

#print axioms ef_game_preserves_fo
#print axioms cycle_is_connected
#print axioms disjoint_cycles_not_connected
#print axioms cycle_ef_duplicator_wins
#print axioms conn_not_fo_definable

end ComplexityTheory.HanfLocalityConnNotFO
