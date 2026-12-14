/-!
# Theorem 180: Karp's Set Cover, Hitting Set Duality & Exact 3-Cover Reductions

## Formalized Results
1. `setCover_iff_hittingSet_dual`: Exact hypergraph duality between Set Cover and Hitting Set.
2. `vertexCover_iff_setCover`: Karp's polynomial-time reduction `VERTEXCOVER ≤_p SETCOVER`.
3. `x3c_iff_setCover_exact`: Exact equivalence between Exact 3-Cover (`X3C`) on a `3m`-element
   universe and `m`-set Set Cover when all candidate sets have size 3.
-/

namespace ComplexityTheory.KarpSetCover

/-- A set system (hypergraph) with `m` sets over a universe `Fin u`:
    `mem s x = true` means element `x` belongs to set `s`. -/
abbrev SetSystem (m u : Nat) := Fin m → Fin u → Bool

/-- A `k`-Set Cover: a list of at most `k` set indices whose union covers all of `Fin u`. -/
def HasSetCover {m u : Nat} (F : SetSystem m u) (k : Nat) : Prop :=
  ∃ C : List (Fin m), C.length ≤ k ∧ ∀ x : Fin u, ∃ s ∈ C, F s x = true

/-- A `k`-Hitting Set: a list of at most `k` universe elements hitting every set `s : Fin m`. -/
def HasHittingSet {m u : Nat} (F : SetSystem m u) (k : Nat) : Prop :=
  ∃ H : List (Fin u), H.length ≤ k ∧ ∀ s : Fin m, ∃ x ∈ H, F s x = true

/-- Dual (transposed) hypergraph swapping elements and sets. -/
def dualSystem {m u : Nat} (F : SetSystem m u) : SetSystem u m :=
  fun x s => F s x

/-- **Theorem 180a (Set Cover ↔ Hitting Set Duality)**:
    `F` has a `k`-Set Cover iff its transpose `dualSystem F` has a `k`-Hitting Set. -/
theorem setCover_iff_hittingSet_dual {m u : Nat} (F : SetSystem m u) (k : Nat) :
    HasSetCover F k ↔ HasHittingSet (dualSystem F) k := by
  rfl

/-- An undirected graph given by a list of `e` edges on `n` vertices. -/
structure EdgeGraph (n e : Nat) where
  src : Fin e → Fin n
  dst : Fin e → Fin n

/-- A `k`-Vertex Cover of `G`: at most `k` vertices touching every edge. -/
def HasVertexCover {n e : Nat} (G : EdgeGraph n e) (k : Nat) : Prop :=
  ∃ V : List (Fin n), V.length ≤ k ∧ ∀ j : Fin e, G.src j ∈ V ∨ G.dst j ∈ V

/-- Karp's reduction `VERTEXCOVER → SETCOVER`:
    each vertex `v` becomes the set of edges incident to `v`. -/
def vcToSetCover {n e : Nat} (G : EdgeGraph n e) : SetSystem n e :=
  fun v j => decide (G.src j = v ∨ G.dst j = v)

/-- **Theorem 180b (Karp's Vertex Cover → Set Cover Reduction)**:
    `G` has a `k`-Vertex Cover iff `vcToSetCover G` has a `k`-Set Cover. -/
theorem vertexCover_iff_setCover {n e : Nat} (G : EdgeGraph n e) (k : Nat) :
    HasVertexCover G k ↔ HasSetCover (vcToSetCover G) k := by
  constructor
  · rintro ⟨V, hlen, hcov⟩
    refine ⟨V, hlen, fun j => ?_⟩
    rcases hcov j with hs | hd
    · exact ⟨G.src j, hs, by simp [vcToSetCover]⟩
    · exact ⟨G.dst j, hd, by simp [vcToSetCover]⟩
  · rintro ⟨V, hlen, hcov⟩
    refine ⟨V, hlen, fun j => ?_⟩
    obtain ⟨v, hv, hinc⟩ := hcov j
    simp only [vcToSetCover, decide_eq_true_eq] at hinc
    rcases hinc with rfl | rfl
    · left; exact hv
    · right; exact hv

/-- Size of a single set `s` in a set system. -/
def setCard {m u : Nat} (F : SetSystem m u) (s : Fin m) : Nat :=
  (List.finRange u).countP (F s)

/-- Exact 3-Cover (`X3C`): a collection `C` of sets from `F` that partitions `Fin u`
    (every element belongs to a unique `s ∈ C`, with `C.Nodup`). -/
def HasExactCover {m u : Nat} (F : SetSystem m u) : Prop :=
  ∃ C : List (Fin m), C.Nodup ∧
    (∀ x : Fin u, ∃ s ∈ C, F s x = true) ∧
    (∀ s₁ ∈ C, ∀ s₂ ∈ C, ∀ x : Fin u, F s₁ x = true → F s₂ x = true → s₁ = s₂)

/-- Double-counting helper: sum of `countP (F s)` over `s ∈ C` equals sum over `x ∈ finRange u`
    of how many `s ∈ C` contain `x`. -/
def sumList {α : Type} (l : List α) (f : α → Nat) : Nat :=
  l.foldl (fun acc x => acc + f x) 0

theorem sumList_cons {α : Type} (a : α) (t : List α) (f : α → Nat) :
    sumList (a :: t) f = f a + sumList t f := by
  suffices h : ∀ init, t.foldl (fun acc x => acc + f x) (init + f a) =
      init + (f a + t.foldl (fun acc x => acc + f x) 0) by
    simpa [sumList] using h 0
  induction t with
  | nil => intro init; simp
  | cons b rest ih =>
    intro init
    simp only [List.foldl_cons]
    have h1 := ih (init + f b)
    have h2 := ih (f b)
    -- Simpler: use foldl shift lemma
    clear h1 h2
    suffices shift : ∀ (l : List α) (k : Nat),
        l.foldl (fun acc x => acc + f x) k = k + l.foldl (fun acc x => acc + f x) 0 by
      rw [shift rest (init + f a + f b), shift rest (0 + f b)]
      omega
    intro l
    induction l with
    | nil => intro k; simp
    | cons c cs ihc =>
      intro k
      simp only [List.foldl_cons]
      rw [ihc (k + f c), ihc (0 + f c)]
      omega

theorem sumList_const {α : Type} (l : List α) (c : Nat) :
    sumList l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [sumList]
  | cons a t ih =>
    rw [sumList_cons, ih, List.length_cons, Nat.succ_mul]
    omega

theorem sumList_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : sumList l f ≤ sumList l g := by
  induction l with
  | nil => simp [sumList]
  | cons a t ih =>
    rw [sumList_cons, sumList_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem sumList_strict_of_gt {α : Type} (l : List α) (f g : α → Nat)
    (hle : ∀ x ∈ l, f x ≤ g x)
    (hgt : ∃ x ∈ l, f x < g x) : sumList l f < sumList l g := by
  induction l with
  | nil => obtain ⟨_, hm, _⟩ := hgt; simp at hm
  | cons a t ih =>
    obtain ⟨x, hx, hlt⟩ := hgt
    rw [sumList_cons, sumList_cons]
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hxt
    · have hrest := sumList_le t f g (fun y hy => hle y (List.mem_cons_of_mem x hy))
      omega
    · have ha := hle a (List.mem_cons_self ..)
      have hrest := ih (fun y hy => hle y (List.mem_cons_of_mem a hy)) ⟨x, hxt, hlt⟩
      omega

theorem double_count_incidence {α β : Type} (A : List α) (B : List β) (p : α → β → Bool) :
    sumList A (fun a => B.countP (p a)) = sumList B (fun b => A.countP (fun a => p a b)) := by
  induction A with
  | nil =>
    simp only [sumList, List.foldl_nil]
    have hzero : sumList B (fun _ => 0) = 0 := by rw [sumList_const]; simp
    exact hzero.symm
  | cons a t ih =>
    rw [sumList_cons, ih]
    -- Show `B.countP (p a) + sumList B f = sumList B (fun b => (if p a b then 1 else 0) + f b)`
    clear ih
    induction B with
    | nil => simp [sumList]
    | cons b bs ihb =>
      rw [List.countP_cons, sumList_cons, sumList_cons, List.countP_cons]
      cases p a b <;> simp <;> omega

theorem countP_ge_one_of_mem {α : Type} {l : List α} {p : α → Bool} {x : α}
    (hx : x ∈ l) (hpx : p x = true) : 1 ≤ l.countP p := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.mem_cons] at hx
    simp only [List.countP_cons]
    rcases hx with rfl | hxt
    · rw [hpx]; simp
    · have := ih hxt; cases p a <;> omega

theorem countP_ge_two_of_two_mem {α : Type} {l : List α} {p : α → Bool} {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) (hpx : p x = true) (hpy : p y = true) :
    2 ≤ l.countP p := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.mem_cons] at hx hy
    simp only [List.countP_cons]
    rcases hx with rfl | hxt
    · rcases hy with rfl | hyt
      · exact absurd rfl hne
      · rw [hpx]; simp only [ite_true]; have := countP_ge_one_of_mem hyt hpy; omega
    · rcases hy with rfl | hyt
      · rw [hpy]; simp only [ite_true]; have := countP_ge_one_of_mem hxt hpx; omega
      · have := ih hxt hyt; cases p a <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> omega

/-- **Theorem 180c (Exact 3-Cover ↔ `k`-Set Cover on 3-Uniform Systems)**:
    If every set in `F` has cardinality 3 and the universe has size `3 * k`, then
    `F` has an Exact 3-Cover if and only if `F` has a `k`-Set Cover. -/
theorem x3c_iff_setCover_exact {m k : Nat} (F : SetSystem m (3 * k))
    (h3 : ∀ s : Fin m, setCard F s = 3) :
    HasExactCover F ↔ HasSetCover F k := by
  constructor
  · rintro ⟨C, hnodup, hcov, hdisj⟩
    -- Double-count incidences: `3 * C.length = 3 * k`, hence `C.length = k`.
    have hdc := double_count_incidence C (List.finRange (3 * k)) F
    have hlhs : sumList C (fun s => (List.finRange (3 * k)).countP (F s)) = C.length * 3 := by
      have : ∀ s ∈ C, (List.finRange (3 * k)).countP (F s) = 3 := fun s _ => h3 s
      calc sumList C (fun s => (List.finRange (3 * k)).countP (F s))
          = sumList C (fun _ => 3) := by
            clear hdc hcov hdisj hnodup
            induction C with
            | nil => rfl
            | cons a t ih =>
              rw [sumList_cons, sumList_cons, this a (List.mem_cons_self ..),
                  ih (fun s hs => this s (List.mem_cons_of_mem a hs))]
        _ = C.length * 3 := sumList_const C 3
    have hrhs : sumList (List.finRange (3 * k)) (fun x => C.countP (fun s => F s x)) = 3 * k := by
      have heach : ∀ x ∈ List.finRange (3 * k), C.countP (fun s => F s x) = 1 := by
        intro x _
        obtain ⟨s0, hs0, hfx⟩ := hcov x
        have hge : 1 ≤ C.countP (fun s => F s x) := countP_ge_one_of_mem hs0 hfx
        have hle : C.countP (fun s => F s x) ≤ 1 := by
          clear hdc hlhs h3 hcov hge
          induction C with
          | nil => simp at hs0
          | cons a t ih =>
            simp only [List.nodup_cons] at hnodup
            simp only [List.countP_cons]
            cases hfa : F a x
            · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              simp only [List.mem_cons] at hs0
              rcases hs0 with rfl | hst
              · rw [hfx] at hfa; cases hfa
              · exact ih hnodup.2
                  (fun s₁ h₁ s₂ h₂ y hy₁ hy₂ => hdisj s₁ (List.mem_cons_of_mem a h₁) s₂ (List.mem_cons_of_mem a h₂) y hy₁ hy₂)
                  hst
            · have hzero : t.countP (fun s => F s x) = 0 := by
                rw [List.countP_eq_zero]
                intro s hst hfs
                have heq : a = s := hdisj a (List.mem_cons_self ..) s (List.mem_cons_of_mem a hst) x hfa hfs
                subst heq
                exact hnodup.1 hst
              rw [hzero]; simp
        omega
      have hsum_eq : ∀ (L : List (Fin (3 * k))),
          (∀ x ∈ L, C.countP (fun s => F s x) = 1) →
          sumList L (fun x => C.countP (fun s => F s x)) = sumList L (fun _ => 1) := by
        intro L hL
        induction L with
        | nil => rfl
        | cons a t ih =>
          rw [sumList_cons, sumList_cons, hL a (List.mem_cons_self ..),
              ih (fun x hx => hL x (List.mem_cons_of_mem a hx))]
      calc sumList (List.finRange (3 * k)) (fun x => C.countP (fun s => F s x))
          = sumList (List.finRange (3 * k)) (fun _ => 1) := hsum_eq _ heach
        _ = (List.finRange (3 * k)).length * 1 := sumList_const _ 1
        _ = 3 * k := by simp [List.length_finRange]
    rw [hlhs, hrhs] at hdc
    exact ⟨C, by omega, hcov⟩
  · rintro ⟨C, hlen, hcov⟩
    -- Deduplicate `C` into a `Nodup` list `C'` with `C'.length ≤ C.length` and same membership.
    have hdedup : ∀ (L : List (Fin m)), ∃ L' : List (Fin m),
        L'.Nodup ∧ L'.length ≤ L.length ∧ ∀ s, s ∈ L → s ∈ L' := by
      intro L
      induction L with
      | nil => exact ⟨[], List.nodup_nil, Nat.le_refl 0, fun _ h => h⟩
      | cons a t ih =>
        obtain ⟨t', hnd, hlt, hmem⟩ := ih
        by_cases ha : a ∈ t'
        · refine ⟨t', hnd, by simp; omega, fun s hs => ?_⟩
          simp only [List.mem_cons] at hs
          rcases hs with rfl | hst
          · exact ha
          · exact hmem s hst
        · refine ⟨a :: t', List.nodup_cons.mpr ⟨ha, hnd⟩, by simp; omega, fun s hs => ?_⟩
          simp only [List.mem_cons] at hs ⊢
          rcases hs with rfl | hst
          · left; rfl
          · right; exact hmem s hst
    obtain ⟨C', hnodup, hlen_le, hmem_sub⟩ := hdedup C
    have hlen' : C'.length ≤ k := Nat.le_trans hlen_le hlen
    have hcov' : ∀ x : Fin (3 * k), ∃ s ∈ C', F s x = true := by
      intro x
      obtain ⟨s, hs, hfs⟩ := hcov x
      exact ⟨s, hmem_sub s hs, hfs⟩
    refine ⟨C', hnodup, hcov', ?_⟩
    intro s₁ hs₁ s₂ hs₂ x₀ hf1 hf2
    by_cases hne : s₁ = s₂
    · exact hne
    · exfalso
      have hdc := double_count_incidence C' (List.finRange (3 * k)) F
      have hlhs : sumList C' (fun s => (List.finRange (3 * k)).countP (F s)) = C'.length * 3 := by
        have hsum3 : ∀ L : List (Fin m), sumList L (fun s => (List.finRange (3 * k)).countP (F s)) = sumList L (fun _ => 3) := by
          intro L
          induction L with
          | nil => rfl
          | cons a t ih =>
            have ha : (List.finRange (3 * k)).countP (F a) = 3 := h3 a
            rw [sumList_cons, sumList_cons, ha, ih]
        rw [hsum3 C', sumList_const]
      have hge1 : ∀ x ∈ List.finRange (3 * k), 1 ≤ C'.countP (fun s => F s x) := by
        intro x _
        obtain ⟨s, hs, hfs⟩ := hcov' x
        exact countP_ge_one_of_mem hs hfs
      have hge2 : 1 < C'.countP (fun s => F s x₀) := by
        have := countP_ge_two_of_two_mem (p := fun s => F s x₀) hs₁ hs₂ hne hf1 hf2
        omega
      have hgt : sumList (List.finRange (3 * k)) (fun _ => 1) <
          sumList (List.finRange (3 * k)) (fun x => C'.countP (fun s => F s x)) :=
        sumList_strict_of_gt (List.finRange (3 * k)) (fun _ => 1) (fun x => C'.countP (fun s => F s x))
          hge1 ⟨x₀, List.mem_finRange x₀, hge2⟩
      rw [sumList_const, List.length_finRange, Nat.mul_one, ← hdc, hlhs] at hgt
      omega

#print axioms setCover_iff_hittingSet_dual
#print axioms vertexCover_iff_setCover
#print axioms x3c_iff_setCover_exact

end ComplexityTheory.KarpSetCover
