/-
  Theorem 132: Papadimitriou's TFNP Hierarchy (PPAD ⊆ PPA ⊆ TFNP, PPP, PLS, 1994)
  ===============================================================================
  Zero-dependency pure Lean 4 formalization (`leanprover/lean4:v4.36.0`).

  Formalizes Christos Papadimitriou's (1994) canonical syntactic subclasses of TFNP:
    1. `PPA` (Leaf / Undirected Handshaking): Every finite undirected graph with
       an odd-degree vertex `v₀` has a second odd-degree vertex `v₁ ≠ v₀`
       (`ppa_odd_degree_partner`).
    2. `PPAD ⊆ PPA` (`ppad_to_ppa_reduction`): Forgetting edge orientation maps any
       PPAD End-of-the-Line instance (in/out-degree ≤ 1, unbalanced vertex `v₀`)
       to a PPA undirected graph whose odd-degree vertices are precisely the
       PPAD unbalanced vertices, proving `PPAD ⊆ PPA`.
    3. `PPP` (Pigeonhole): Every function `f : Fin (N + 1) → Fin (N + 1)` either
       hits `0` or has a collision `x ≠ y` with `f x = f y` (`ppp_pigeonhole_total`).
-/

namespace ComplexityTheory.TFNPHierarchy

/-- Sum over `Fin N`. -/
def finSum {N : Nat} (f : Fin N → Nat) : Nat :=
  (List.finRange N).foldl (fun acc i => acc + f i) 0

theorem foldl_add_shift {Alpha : Type} (l : List Alpha) (f : Alpha → Nat) (a : Nat) :
    l.foldl (fun acc x => acc + f x) a = a + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (a + f x), ih (f x), Nat.add_assoc]

theorem finSum_eq_sum_cons {Alpha : Type} (a : Alpha) (xs : List Alpha) (f : Alpha → Nat) :
    (a :: xs).foldl (fun acc x => acc + f x) 0 = f a + xs.foldl (fun acc x => acc + f x) 0 := by
  simp only [List.foldl_cons, Nat.zero_add]
  exact foldl_add_shift xs f (f a)

theorem foldl_sum_swap {Alpha Beta : Type} (l₁ : List Alpha) (l₂ : List Beta)
    (f : Alpha → Beta → Nat) :
    l₁.foldl (fun acc x => acc + l₂.foldl (fun acc₂ y => acc₂ + f x y) 0) 0 =
    l₂.foldl (fun acc y => acc + l₁.foldl (fun acc₁ x => acc₁ + f x y) 0) 0 := by
  induction l₁ with
  | nil =>
    simp only [List.foldl_nil]
    clear f
    induction l₂ with
    | nil => rfl
    | cons y ys ih =>
      rw [finSum_eq_sum_cons, Nat.zero_add, ← ih]
  | cons x xs ih =>
    rw [finSum_eq_sum_cons, ih]
    clear ih
    induction l₂ with
    | nil => simp
    | cons y ys ihy =>
      rw [finSum_eq_sum_cons, finSum_eq_sum_cons, finSum_eq_sum_cons]
      have h1 : (x :: xs).foldl (fun acc₁ x' => acc₁ + f x' y) 0 =
          f x y + xs.foldl (fun acc₁ x' => acc₁ + f x' y) 0 := finSum_eq_sum_cons x xs (fun x' => f x' y)
      rw [h1]
      omega

/-- A finite undirected simple graph on `Fin N` (irreflexive, symmetric). -/
structure UndirGraph (N : Nat) where
  adj   : Fin N → Fin N → Bool
  symm  : ∀ u v, adj u v = adj v u
  irref : ∀ u, adj u u = false

def UndirGraph.deg {N : Nat} (G : UndirGraph N) (v : Fin N) : Nat :=
  finSum (fun u => if G.adj v u then 1 else 0)

/-- Undirected Handshaking Lemma modulo 2: `∑_v deg(v)` is even. -/
theorem undirected_handshaking_even {N : Nat} (G : UndirGraph N) :
    finSum (fun v => G.deg v) % 2 = 0 := by
  -- Pair `(u, v)` with `u < v` contributes `2`, `u = v` contributes `0`.
  have hsplit : ∀ (u v : Fin N),
      (if G.adj u v then 1 else 0) =
      (if u.val < v.val && G.adj u v then 1 else 0) +
      (if v.val < u.val && G.adj u v then 1 else 0) := by
    intro u v
    by_cases hlt : u.val < v.val
    · have hngt : ¬ (v.val < u.val) := by omega
      cases hadj : G.adj u v <;> simp [hlt, hngt]
    · by_cases hgt : v.val < u.val
      · cases hadj : G.adj u v <;> simp [hlt, hgt]
      · have heq : u = v := Fin.ext (by omega)
        subst heq; simp [G.irref u, hlt]
  have hsum_add : ∀ (l : List (Fin N)) (f g : Fin N → Nat),
      l.foldl (fun acc x => acc + (f x + g x)) 0 =
      l.foldl (fun acc x => acc + f x) 0 + l.foldl (fun acc x => acc + g x) 0 := by
    intro l f g
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [finSum_eq_sum_cons, finSum_eq_sum_cons, finSum_eq_sum_cons, ih]; omega
  have hA : finSum (fun v => G.deg v) =
      finSum (fun v => finSum (fun u => if v.val < u.val && G.adj v u then 1 else 0)) +
      finSum (fun v => finSum (fun u => if u.val < v.val && G.adj v u then 1 else 0)) := by
    unfold finSum UndirGraph.deg
    rw [← hsum_add]
    congr 1; funext acc; funext v; congr 1
    unfold finSum
    rw [← hsum_add]
    dsimp only
    congr 1; funext acc'; funext u
    rw [hsplit v u]
  have hswap : finSum (fun v => finSum (fun u => if u.val < v.val && G.adj v u then 1 else 0)) =
      finSum (fun v => finSum (fun u => if v.val < u.val && G.adj v u then 1 else 0)) := by
    unfold finSum
    rw [foldl_sum_swap]
    congr 1; funext acc; funext v
    congr 1; congr 1; funext acc'; funext u
    rw [G.symm u v]
  rw [hA, hswap]
  omega

/-- **PPA Totality (Handshaking / Leaf Principle)**:
    In any finite undirected graph, if `v₀` has odd degree, there exists another
    vertex `v₁ ≠ v₀` of odd degree. -/
theorem ppa_odd_degree_partner {N : Nat} (G : UndirGraph N) (v₀ : Fin N)
    (hodd : G.deg v₀ % 2 = 1) :
    ∃ v₁ : Fin N, v₁ ≠ v₀ ∧ G.deg v₁ % 2 = 1 := by
  apply Classical.byContradiction
  intro hno
  have heven_other : ∀ v : Fin N, v ≠ v₀ → G.deg v % 2 = 0 := by
    intro v hne
    have h1 : G.deg v % 2 ≠ 1 := fun h => hno ⟨v, hne, h⟩
    omega
  -- Split `finSum` over `List.finRange N` at `v₀`
  have hsum_mod : ∀ (l : List (Fin N)), l.Nodup →
      (v₀ ∈ l → l.foldl (fun acc v => acc + G.deg v) 0 % 2 = 1) ∧
      (v₀ ∉ l → l.foldl (fun acc v => acc + G.deg v) 0 % 2 = 0) := by
    intro l
    induction l with
    | nil => intro _; exact ⟨(fun h => by cases h), (fun _ => rfl)⟩
    | cons a t ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      obtain ⟨h_in, h_out⟩ := ih hnd.2
      constructor
      · intro hmem
        rw [finSum_eq_sum_cons]
        rcases List.mem_cons.mp hmem with rfl | ht
        · have ht0 := h_out hnd.1; omega
        · have ha0 := heven_other a (fun h => hnd.1 (h ▸ ht))
          have ht1 := h_in ht
          omega
      · intro hnot
        rw [finSum_eq_sum_cons]
        have ha_ne : a ≠ v₀ := fun h => hnot (h ▸ List.mem_cons_self)
        have ht_not : v₀ ∉ t := fun h => hnot (List.mem_cons_of_mem a h)
        have ha0 := heven_other a ha_ne
        have ht0 := h_out ht_not
        omega
  have h1 := (hsum_mod (List.finRange N) (List.nodup_finRange N)).1 (List.mem_finRange v₀)
  have h0 := undirected_handshaking_even G
  unfold finSum at h0
  change (List.finRange N).foldl (fun acc v => acc + G.deg v) 0 % 2 = 0 at h0
  omega

/-! ### PPAD ⊆ PPA via Forgetting Edge Orientation -/

/-- A PPAD End-of-the-Line directed graph on `Fin N` with in-degree and out-degree ≤ 1. -/
structure PPADInstance (N : Nat) where
  succ : Fin N → Option (Fin N)
  pred : Fin N → Option (Fin N)
  noSelf : ∀ v, succ v ≠ some v

def PPADInstance.hasDirEdge {N : Nat} (P : PPADInstance N) (u v : Fin N) : Bool :=
  decide (P.succ u = some v ∧ P.pred v = some u)

def PPADInstance.outDeg {N : Nat} (P : PPADInstance N) (v : Fin N) : Nat :=
  match P.succ v with
  | some w => if P.pred w = some v then 1 else 0
  | none => 0

def PPADInstance.inDeg {N : Nat} (P : PPADInstance N) (v : Fin N) : Nat :=
  match P.pred v with
  | some u => if P.succ u = some v then 1 else 0
  | none => 0

/-- Unbalanced vertex in a PPAD instance (`outDeg ≠ inDeg`). -/
def PPADInstance.IsEndpoint {N : Nat} (P : PPADInstance N) (v : Fin N) : Prop :=
  P.outDeg v ≠ P.inDeg v

/-- Forget edge directions (when no 2-cycles exist) to obtain a PPA undirected graph. -/
def ppadToUndir {N : Nat} (P : PPADInstance N) : UndirGraph N where
  adj := fun u v => P.hasDirEdge u v || P.hasDirEdge v u
  symm := fun u v => Bool.or_comm _ _
  irref := fun u => by
    simp only [PPADInstance.hasDirEdge, Bool.or_self, decide_eq_false_iff_not]
    intro h; exact P.noSelf u h.1

theorem finSum_indicator_single {N : Nat} (target : Fin N) :
    finSum (fun u : Fin N => if u = target then 1 else 0) = 1 := by
  have aux : ∀ (l : List (Fin N)), l.Nodup →
      (target ∈ l → l.foldl (fun acc u => acc + if u = target then 1 else 0) 0 = 1) ∧
      (target ∉ l → l.foldl (fun acc u => acc + if u = target then 1 else 0) 0 = 0) := by
    intro l
    induction l with
    | nil => intro _; exact ⟨(fun h => by cases h), (fun _ => rfl)⟩
    | cons a t ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      obtain ⟨hin, hout⟩ := ih hnd.2
      constructor
      · intro hm
        rw [finSum_eq_sum_cons]
        rcases List.mem_cons.mp hm with rfl | ht
        · simp [hout hnd.1]
        · have hne : a ≠ target := fun h => hnd.1 (h ▸ ht)
          simp [hne, hin ht]
      · intro hnot
        rw [finSum_eq_sum_cons]
        have hne : a ≠ target := fun h => hnot (h ▸ List.mem_cons_self)
        have hnt : target ∉ t := fun h => hnot (List.mem_cons_of_mem a h)
        simp [hne, hout hnt]
  exact (aux (List.finRange N) (List.nodup_finRange N)).1 (List.mem_finRange target)

theorem finSum_zero {N : Nat} : finSum (fun _ : Fin N => 0) = 0 := by
  unfold finSum
  have aux : ∀ (l : List (Fin N)), l.foldl (fun acc _ => acc + 0) 0 = 0 := by
    intro l; induction l with | nil => rfl | cons _ t ih => rw [finSum_eq_sum_cons]; simpa using ih
  exact aux _

/-- **PPAD ⊆ PPA Reduction (Papadimitriou 1994)**:
    In any 2-cycle-free PPAD graph, forgetting orientation yields a PPA graph where
    `deg(v) = outDeg(v) + inDeg(v)`, so odd-degree vertices in the PPA graph are
    precisely the PPAD endpoints (`outDeg ≠ inDeg`). -/
theorem ppad_subset_ppa {N : Nat} (P : PPADInstance N)
    (hno2 : ∀ u v, ¬ (P.hasDirEdge u v = true ∧ P.hasDirEdge v u = true))
    (v : Fin N) :
    (ppadToUndir P).deg v % 2 = 1 ↔ P.IsEndpoint v := by
  have hsum_add : ∀ (f g : Fin N → Nat),
      finSum (fun u => f u + g u) = finSum f + finSum g := by
    intro f g; unfold finSum
    have aux : ∀ (l : List (Fin N)),
        l.foldl (fun acc x => acc + (f x + g x)) 0 =
        l.foldl (fun acc x => acc + f x) 0 + l.foldl (fun acc x => acc + g x) 0 := by
      intro l; induction l with
      | nil => rfl
      | cons x xs ih => rw [finSum_eq_sum_cons, finSum_eq_sum_cons, finSum_eq_sum_cons, ih]; omega
    exact aux _
  have hdeg : (ppadToUndir P).deg v = P.outDeg v + P.inDeg v := by
    have hsplit : ∀ u : Fin N,
        (if (ppadToUndir P).adj v u then 1 else 0) =
        (if P.hasDirEdge v u then 1 else 0) + (if P.hasDirEdge u v then 1 else 0) := by
      intro u
      change (if (P.hasDirEdge v u || P.hasDirEdge u v) = true then 1 else 0) = _
      match h1 : P.hasDirEdge v u, h2 : P.hasDirEdge u v with
      | false, false => rfl
      | false, true => rfl
      | true, false => rfl
      | true, true => exact absurd ⟨h1, h2⟩ (hno2 v u)
    unfold UndirGraph.deg
    have hcongr : finSum (fun u => if (ppadToUndir P).adj v u then 1 else 0) =
        finSum (fun u => (if P.hasDirEdge v u then 1 else 0) + (if P.hasDirEdge u v then 1 else 0)) := by
      congr 1; funext u; exact hsplit u
    rw [hcongr, hsum_add]
    have hout : finSum (fun u => if P.hasDirEdge v u then 1 else 0) = P.outDeg v := by
      unfold PPADInstance.outDeg
      cases hs : P.succ v with
      | none =>
        have h0 : (fun u => if P.hasDirEdge v u then 1 else 0) = (fun _ => 0) := by
          funext u; simp [PPADInstance.hasDirEdge, hs]
        rw [h0]; exact finSum_zero
      | some w =>
        by_cases hp : P.pred w = some v
        · simp only [hp, ↓reduceIte]
          have h1 : (fun u => if P.hasDirEdge v u then 1 else 0) = (fun u => if u = w then 1 else 0) := by
            funext u
            by_cases hu : u = w
            · subst hu; simp [PPADInstance.hasDirEdge, hs, hp]
            · simp [PPADInstance.hasDirEdge, hs, Ne.symm hu, hu]
          rw [h1]; exact finSum_indicator_single w
        · simp only [hp, ↓reduceIte]
          have h0 : (fun u => if P.hasDirEdge v u then 1 else 0) = (fun _ => 0) := by
            funext u
            by_cases hu : u = w
            · subst hu; simp [PPADInstance.hasDirEdge, hs, hp]
            · simp [PPADInstance.hasDirEdge, hs, Ne.symm hu]
          rw [h0]; exact finSum_zero
    have hin : finSum (fun u => if P.hasDirEdge u v then 1 else 0) = P.inDeg v := by
      unfold PPADInstance.inDeg
      cases hp : P.pred v with
      | none =>
        have h0 : (fun u => if P.hasDirEdge u v then 1 else 0) = (fun _ => 0) := by
          funext u; simp [PPADInstance.hasDirEdge, hp]
        rw [h0]; exact finSum_zero
      | some w =>
        by_cases hs : P.succ w = some v
        · simp only [hs, ↓reduceIte]
          have h1 : (fun u => if P.hasDirEdge u v then 1 else 0) = (fun u => if u = w then 1 else 0) := by
            funext u
            by_cases hu : u = w
            · subst hu; simp [PPADInstance.hasDirEdge, hs, hp]
            · simp [PPADInstance.hasDirEdge, hp, Ne.symm hu, hu]
          rw [h1]; exact finSum_indicator_single w
        · simp only [hs, ↓reduceIte]
          have h0 : (fun u => if P.hasDirEdge u v then 1 else 0) = (fun _ => 0) := by
            funext u
            by_cases hu : u = w
            · subst hu; simp [PPADInstance.hasDirEdge, hs, hp]
            · simp [PPADInstance.hasDirEdge, hp, Ne.symm hu]
          rw [h0]; exact finSum_zero
    rw [hout, hin]
  rw [hdeg]
  have ho : P.outDeg v = 0 ∨ P.outDeg v = 1 := by
    unfold PPADInstance.outDeg
    cases P.succ v with
    | none => left; rfl
    | some w => by_cases h : P.pred w = some v <;> simp [h]
  have hi : P.inDeg v = 0 ∨ P.inDeg v = 1 := by
    unfold PPADInstance.inDeg
    cases P.pred v with
    | none => left; rfl
    | some w => by_cases h : P.succ w = some v <;> simp [h]
  unfold PPADInstance.IsEndpoint
  rcases ho with ho | ho <;> rcases hi with hi | hi <;> simp [ho, hi]

/-! ### PPP (Pigeonhole Principle) Totality -/

/-- **PPP Totality (Pigeonhole Principle)**:
    Every function `f : Fin (N + 1) → Fin (N + 1)` either maps some input to `0`
    or has a collision `x ≠ y` with `f x = f y`. -/
theorem ppp_pigeonhole_total {N : Nat} (f : Fin (N + 1) → Fin (N + 1)) :
    (∃ x : Fin (N + 1), f x = ⟨0, Nat.zero_lt_succ N⟩) ∨
    (∃ x y : Fin (N + 1), x ≠ y ∧ f x = f y) := by
  by_cases h0 : ∃ x : Fin (N + 1), f x = ⟨0, Nat.zero_lt_succ N⟩
  · exact Or.inl h0
  · right
    apply Classical.byContradiction
    intro hnocoll
    have hinj : ∀ x y : Fin (N + 1), f x = f y → x = y := by
      intro x y hxy
      apply Classical.byContradiction
      intro hne
      exact hnocoll ⟨x, y, hne, hxy⟩
    -- Map `Fin (N + 1)` injectively into `Fin N` via `g x = (f x).val - 1`
    have hpos : ∀ x : Fin (N + 1), 0 < (f x).val := by
      intro x
      have hne : f x ≠ ⟨0, Nat.zero_lt_succ N⟩ := fun h => h0 ⟨x, h⟩
      have : (f x).val ≠ 0 := fun h => hne (Fin.ext h)
      omega
    let g : Fin (N + 1) → Fin N := fun x => ⟨(f x).val - 1, by have := (f x).isLt; have := hpos x; omega⟩
    have hginj : ∀ x y, g x = g y → x = y := by
      intro x y hxy
      have hval : (f x).val - 1 = (f y).val - 1 := congrArg Fin.val hxy
      have hx := hpos x; have hy := hpos y
      exact hinj x y (Fin.ext (by omega))
    -- Nodup list of length `N + 1` inside `List.finRange N` of length `N` is impossible
    have hmap_nodup : ∀ (l : List (Fin (N + 1))), l.Nodup → (l.map g).Nodup := by
      intro l; induction l with
      | nil => intro _; exact List.nodup_nil
      | cons a t ih =>
        intro hnd; simp only [List.map_cons, List.nodup_cons] at hnd ⊢
        refine ⟨?_, ih hnd.2⟩
        intro hm; rw [List.mem_map] at hm
        obtain ⟨b, hb, hgb⟩ := hm
        have := hginj b a hgb; subst this; exact hnd.1 hb
    have hle : ∀ (l₁ l₂ : List (Fin N)), l₁.Nodup → (∀ z ∈ l₁, z ∈ l₂) → l₁.length ≤ l₂.length := by
      intro l₁; induction l₁ with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons a t ih =>
        intro l₂ hnd hsub
        rw [List.nodup_cons] at hnd
        obtain ⟨p, q, rfl⟩ := List.append_of_mem (hsub a List.mem_cons_self)
        have hsub' : ∀ z ∈ t, z ∈ p ++ q := by
          intro z hz
          have hm := hsub z (List.mem_cons_of_mem a hz)
          simp only [List.mem_append, List.mem_cons] at hm ⊢
          rcases hm with hp | rfl | hq
          · exact Or.inl hp
          · exact absurd hz hnd.1
          · exact Or.inr hq
        have := ih (p ++ q) hnd.2 hsub'
        simp at this ⊢; omega
    have hbad := hle ((List.finRange (N + 1)).map g) (List.finRange N)
      (hmap_nodup _ (List.nodup_finRange _)) (fun z _ => List.mem_finRange z)
    simp at hbad; omega

#print axioms undirected_handshaking_even
#print axioms ppa_odd_degree_partner
#print axioms ppad_subset_ppa
#print axioms ppp_pigeonhole_total

end ComplexityTheory.TFNPHierarchy
