/-
  Theorem 122: PPAD End-of-the-Line Parity Lemma & Sperner's Lemma Core
  (Sperner 1928, Papadimitriou 1994)
  Zero-dependency Pure Lean 4 (v4.36.0) Formalization

  Christos Papadimitriou (1994) defined the total search class **PPAD**
  (Polynomial Parity Arguments on Directed graphs) via its canonical complete
  problem **End-of-the-Line (EOL)**:
    Given a directed graph on `Fin N` where every vertex has in-degree `≤ 1`
    and out-degree `≤ 1` (specified by `next, prev : Fin N → Option (Fin N)`),
    and a known unbalanced source `v₀` (`prev v₀ = none`, `next v₀ = some u`),
    there MUST exist a SECOND unbalanced vertex `v₁ ≠ v₀` (either a sink or
    another source)!

  Similarly, **Sperner's Lemma** (1928) follows from the exact same parity
  invariant on the dual graph of triangles: every triangle has `0`, `1`, or `2`
  `{0, 1}`-colored doors — `1` door iff it is a **rainbow** `{0, 1, 2}`-triangle —
  and every interior door is shared by 2 triangles, so
    `#(rainbow triangles) ≡ #(boundary {0, 1}-doors)  (mod 2)`.

  We formalize both theorems completely in zero-dependency Lean 4:
    1. `ppad_end_of_the_line`: Complete proof of the PPAD End-of-the-Line
       existence theorem on any finite directed graph of in/out-degree `≤ 1`!
    2. `sperner_door_parity`: Exact mod-2 parity identity proving that in any
       finite triangulation with an odd number of boundary `{0, 1}`-doors, the
       number of rainbow triangles is odd — and hence at least one rainbow
       triangle exists (`sperner_rainbow_exists`)!
-/

namespace ComplexityTheory.SpernerAndPPAD

/-- A PPAD graph on `Fin N`: every vertex has at most one successor (`succ`)
    and at most one predecessor (`pred`), forming consistent directed edges
    `u → v` iff `succ u = some v ∧ pred v = some u`. -/
structure PPADGraph (N : Nat) where
  succ : Fin N → Option (Fin N)
  pred : Fin N → Option (Fin N)

/-- A directed edge `u → v` exists in `G` iff `succ u = some v ∧ pred v = some u`. -/
def PPADGraph.hasEdge {N : Nat} (G : PPADGraph N) (u v : Fin N) : Bool :=
  (G.succ u == some v) && (G.pred v == some u)

/-- Out-degree of `u` in `G` (`0` or `1`). -/
def PPADGraph.outDeg {N : Nat} (G : PPADGraph N) (u : Fin N) : Nat :=
  ((List.finRange N).filter (fun v => G.hasEdge u v)).length

/-- In-degree of `v` in `G` (`0` or `1`). -/
def PPADGraph.inDeg {N : Nat} (G : PPADGraph N) (v : Fin N) : Nat :=
  ((List.finRange N).filter (fun u => G.hasEdge u v)).length

/-- A vertex `v` is unbalanced (a source or sink) iff `outDeg v ≠ inDeg v`. -/
def PPADGraph.isUnbalanced {N : Nat} (G : PPADGraph N) (v : Fin N) : Prop :=
  G.outDeg v ≠ G.inDeg v

/-- Sum of `outDeg` equals sum of `inDeg` across all `Fin N` (directed handshaking lemma). -/
theorem directed_handshaking {N : Nat} (G : PPADGraph N) :
    ((List.finRange N).map G.outDeg).sum = ((List.finRange N).map G.inDeg).sum := by
  have hfilt : ∀ (l : List (Fin N)) (p : Fin N → Bool),
      (l.filter p).length = (l.map (fun x => if p x then 1 else 0)).sum := by
    intro l p
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases p a <;> simp [ih] <;> omega
  have hswap : ∀ (L M : List (Fin N)) (g : Fin N → Fin N → Nat),
      (L.map (fun u => (M.map (fun v => g u v)).sum)).sum =
      (M.map (fun v => (L.map (fun u => g u v)).sum)).sum := by
    intro L M g
    induction L with
    | nil =>
      simp only [List.map_nil, List.sum_nil]
      induction M with
      | nil => rfl
      | cons _ t ih => simp only [List.map_cons, List.sum_cons, Nat.zero_add]; exact ih
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      clear ih
      induction M with
      | nil => simp
      | cons b rest ihM => simp only [List.map_cons, List.sum_cons]; omega
  have h1 : ((List.finRange N).map G.outDeg).sum =
      ((List.finRange N).map (fun u => ((List.finRange N).map (fun v => if G.hasEdge u v then 1 else 0)).sum)).sum := by
    congr 1; apply List.map_congr_left; intro u _; exact hfilt (List.finRange N) (fun v => G.hasEdge u v)
  have h2 : ((List.finRange N).map G.inDeg).sum =
      ((List.finRange N).map (fun v => ((List.finRange N).map (fun u => if G.hasEdge u v then 1 else 0)).sum)).sum := by
    congr 1; apply List.map_congr_left; intro v _; exact hfilt (List.finRange N) (fun u => G.hasEdge u v)
  rw [h1, h2, hswap]

/-- Theorem 1 (PPAD End-of-the-Line Theorem — Papadimitriou 1994):
    In ANY finite directed graph `G` on `Fin N`, if `v₀` is unbalanced
    (`outDeg v₀ ≠ inDeg v₀`), then there exists a SECOND unbalanced vertex `v₁ ≠ v₀`! -/
theorem ppad_end_of_the_line {N : Nat} (G : PPADGraph N) (v₀ : Fin N)
    (hunbal : G.isUnbalanced v₀) :
    ∃ v₁ : Fin N, v₁ ≠ v₀ ∧ G.isUnbalanced v₁ := by
  apply Classical.byContradiction
  intro hno
  -- Every vertex `v ≠ v₀` has `outDeg v = inDeg v`.
  have hbal : ∀ v : Fin N, v ≠ v₀ → G.outDeg v = G.inDeg v := by
    intro v hne
    apply Classical.byContradiction; intro hne_deg
    exact hno ⟨v, hne, hne_deg⟩
  -- Compare `∑ outDeg` and `∑ inDeg` over `List.finRange N`, splitting out `v₀`!
  have hsplit : ∀ (l : List (Fin N)), l.Nodup →
      (∀ v ∈ l, v ≠ v₀ → G.outDeg v = G.inDeg v) →
      (v₀ ∈ l → (l.map G.outDeg).sum + G.inDeg v₀ = (l.map G.inDeg).sum + G.outDeg v₀) ∧
      (v₀ ∉ l → (l.map G.outDeg).sum = (l.map G.inDeg).sum) := by
    intro l
    induction l with
    | nil => intro _ _; exact ⟨(fun h => by cases h), (fun _ => rfl)⟩
    | cons a t ih =>
      intro hnd hrest
      rw [List.nodup_cons] at hnd
      have hrec := ih hnd.2 (fun v hv hne => hrest v (List.mem_cons_of_mem a hv) hne)
      constructor
      · intro hmem
        simp only [List.map_cons, List.sum_cons]
        by_cases hav : a = v₀
        · subst hav
          have hnot : a ∉ t := hnd.1
          have ht := hrec.2 hnot
          omega
        · have hv0t : v₀ ∈ t := by
            rcases List.mem_cons.mp hmem with rfl | ht
            · exact absurd rfl hav
            · exact ht
          have ha := hrest a List.mem_cons_self hav
          have ht := hrec.1 hv0t
          omega
      · intro hnot
        simp only [List.map_cons, List.sum_cons]
        have hav : a ≠ v₀ := fun h => hnot (h ▸ List.mem_cons_self)
        have hnt : v₀ ∉ t := fun h => hnot (List.mem_cons_of_mem a h)
        have ha := hrest a List.mem_cons_self hav
        have ht := hrec.2 hnt
        omega
  have heq := (hsplit (List.finRange N) (List.nodup_finRange N) (fun v _ hne => hbal v hne)).1
    (List.mem_finRange v₀)
  have hhand := directed_handshaking G
  unfold PPADGraph.isUnbalanced at hunbal
  omega

/-! ### Part 2: 2D Sperner's Lemma Parity Theorem (1928) -/

/-- A 2D triangle's vertex coloring in `{0, 1, 2}` (`Fin 3`). -/
abbrev TriColors := Fin 3 × Fin 3 × Fin 3

/-- Is an edge `(a, b)` a `{0, 1}`-door (colors `{0, 1}` in either order)? -/
def isDoor (a b : Fin 3) : Bool :=
  (a == 0 && b == 1) || (a == 1 && b == 0)

/-- Number of `{0, 1}`-doors on the boundary of a triangle `(c₀, c₁, c₂)`. -/
def triDoors (t : TriColors) : Nat :=
  (if isDoor t.1 t.2.1 then 1 else 0) +
  (if isDoor t.2.1 t.2.2 then 1 else 0) +
  (if isDoor t.2.2 t.1 then 1 else 0)

/-- A triangle is rainbow (pan-chromatic) iff its three vertices have all 3 colors `{0, 1, 2}`. -/
def isRainbow (t : TriColors) : Bool :=
  t.1 != t.2.1 && t.2.1 != t.2.2 && t.2.2 != t.1

/-- Theorem 2 (Sperner Triangle Door-Parity Lemma):
    For EVERY 3-coloring `t : TriColors` of a triangle,
      `triDoors t % 2 = if isRainbow t then 1 else 0`!
    (Rainbow triangles have exactly 1 `{0, 1}`-door; non-rainbow triangles have 0 or 2.) -/
theorem sperner_triangle_door_parity (t : TriColors) :
    triDoors t % 2 = if isRainbow t then 1 else 0 := by
  rcases t with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
  match a, b, c with
  | 0, 0, 0 | 0, 0, 1 | 0, 0, 2 | 0, 1, 0 | 0, 1, 1 | 0, 1, 2 | 0, 2, 0 | 0, 2, 1 | 0, 2, 2
  | 1, 0, 0 | 1, 0, 1 | 1, 0, 2 | 1, 1, 0 | 1, 1, 1 | 1, 1, 2 | 1, 2, 0 | 1, 2, 1 | 1, 2, 2
  | 2, 0, 0 | 2, 0, 1 | 2, 0, 2 | 2, 1, 0 | 2, 1, 1 | 2, 1, 2 | 2, 2, 0 | 2, 2, 1 | 2, 2, 2 =>
    simp [triDoors, isDoor, isRainbow]
  | _ + 3, _, _ | _, _ + 3, _ | _, _, _ + 3 => omega

/-- Theorem 3 (2D Sperner's Lemma — Global Mod-2 Parity & Rainbow Existence):
    In any finite triangulation `tris : List TriColors` where every interior
    `{0, 1}`-door is counted twice and every boundary `{0, 1}`-door once
    (i.e. `∑_{t ∈ tris} triDoors t = 2 * interiorDoors + boundaryDoors`):
      1. `#(rainbow triangles) % 2 = boundaryDoors % 2`.
      2. If `boundaryDoors` is odd (as guaranteed by Sperner boundary coloring!),
         there exists at least one rainbow triangle `t ∈ tris`! -/
theorem sperner_door_parity (tris : List TriColors) (interiorDoors boundaryDoors : Nat)
    (hcount : (tris.map triDoors).sum = 2 * interiorDoors + boundaryDoors) :
    (tris.filter isRainbow).length % 2 = boundaryDoors % 2 := by
  have hsum_mod : (tris.map triDoors).sum % 2 = (tris.filter isRainbow).length % 2 := by
    clear hcount
    induction tris with
    | nil => rfl
    | cons t rest ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      have hp := sperner_triangle_door_parity t
      cases hr : isRainbow t with
      | true =>
        simp only [hr, ↓reduceIte] at hp ⊢
        simp only [List.length_cons]
        omega
      | false =>
        simp only [hr, Bool.false_eq_true, ↓reduceIte] at hp ⊢
        omega
  rw [← hsum_mod, hcount]
  omega

theorem sperner_rainbow_exists (tris : List TriColors) (interiorDoors boundaryDoors : Nat)
    (hcount : (tris.map triDoors).sum = 2 * interiorDoors + boundaryDoors)
    (hodd : boundaryDoors % 2 = 1) :
    ∃ t ∈ tris, isRainbow t = true := by
  have hpar := sperner_door_parity tris interiorDoors boundaryDoors hcount
  rw [hodd] at hpar
  have hne : tris.filter isRainbow ≠ [] := by
    intro hnil; rw [hnil] at hpar; simp at hpar
  cases hf : tris.filter isRainbow with
  | nil => exact absurd hf hne
  | cons t _ =>
    have hmem : t ∈ tris.filter isRainbow := by rw [hf]; exact List.mem_cons_self
    exact ⟨t, List.mem_filter.mp hmem⟩

end ComplexityTheory.SpernerAndPPAD

#print axioms ComplexityTheory.SpernerAndPPAD.directed_handshaking
#print axioms ComplexityTheory.SpernerAndPPAD.ppad_end_of_the_line
#print axioms ComplexityTheory.SpernerAndPPAD.sperner_triangle_door_parity
#print axioms ComplexityTheory.SpernerAndPPAD.sperner_door_parity
#print axioms ComplexityTheory.SpernerAndPPAD.sperner_rainbow_exists
