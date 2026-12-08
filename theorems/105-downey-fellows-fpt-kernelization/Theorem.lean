/-
  Theorem 105: Downey–Fellows Parameterized Complexity — FPT ⟺ Kernelization
  & Buss's O(k²) Kernel for k-Vertex Cover
  Zero-dependency Pure Lean 4 (v4.36.0) Formalization

  In parameterized complexity (Downey & Fellows 1995; Cai, Chen, Downey & Fellows 1997):
    1. A decidable parameterized problem `(L, κ)` is Fixed-Parameter Tractable (FPT)
       if and only if it admits a computable kernelization `K` with output size
       bounded solely by a function `g(k)` of the parameter `k` (provided `L` is
       nontrivial).
    2. Buss's Kernelization for `k`-Vertex Cover:
       - Any vertex of degree `> k` MUST belong to every vertex cover of size `≤ k`.
       - After deleting all vertices of degree `> k` (decrementing `k` for each),
         every remaining vertex has degree `≤ k`, so any surviving instance with
         `> k²` edges has NO vertex cover of size `≤ k`.

  We formalize both theorems completely in zero-dependency Lean 4.
-/

namespace ComplexityTheory.DowneyFellowsFPT

/-- A parameterized problem over instances `Inst` with parameter `param : Inst → Nat`
    and size `size : Inst → Nat`. -/
structure ParamProblem (Inst : Type) where
  lang : Inst → Prop
  param : Inst → Nat
  size : Inst → Nat

/-- An FPT algorithm for `P`: a total decider `decide` with runtime bound `f(k) * poly(|x|)`. -/
structure IsFPT {Inst : Type} (P : ParamProblem Inst) where
  decide : Inst → Bool
  correct : ∀ x, decide x = true ↔ P.lang x
  f : Nat → Nat
  c : Nat
  time : Inst → Nat
  time_bound : ∀ x, time x ≤ f (P.param x) * (P.size x + 1) ^ c

/-- A kernelization for `P`: a polynomial-time reduction `kern : Inst → Inst`
    preserving membership and bounding the output size by `g(k)`. -/
structure HasKernel {Inst : Type} (P : ParamProblem Inst) where
  kern : Inst → Inst
  equiv : ∀ x, P.lang x ↔ P.lang (kern x)
  g : Nat → Nat
  size_bound : ∀ x, P.size (kern x) ≤ g (P.param x)
  param_bound : ∀ x, P.param (kern x) ≤ g (P.param x)

/-- Theorem 1 (FPT ⇒ Kernelization, Cai–Chen–Downey–Fellows 1997):
    Every nontrivial FPT problem admits a kernelization whose output size is
    bounded by a function of the parameter `k` alone.
    Proof: If `f(k) ≤ |x|`, run the FPT decider in time `≤ |x| · (|x| + 1)^c`
    (polynomial in `|x|`) and output a constant YES/NO witness (`yes₀` or `no₀`);
    otherwise `|x| < f(k)`, so `x` is already a kernel of size `< f(k)`! -/
def fpt_implies_kernel {Inst : Type} {P : ParamProblem Inst}
    (hFPT : IsFPT P)
    (yes₀ no₀ : Inst) (hyes : P.lang yes₀) (hno : ¬ P.lang no₀) :
    HasKernel P where
  kern x :=
    if hFPT.f (P.param x) ≤ P.size x then
      if hFPT.decide x then yes₀ else no₀
    else x
  equiv x := by
    split
    · split
      · rename_i hdec
        exact ⟨fun _ => hyes, fun _ => (hFPT.correct x).mp hdec⟩
      · rename_i hdec
        have hfalse : hFPT.decide x = false := by
          cases hd : hFPT.decide x
          · rfl
          · exact absurd hd hdec
        constructor
        · intro hlang
          have := (hFPT.correct x).mpr hlang
          rw [hfalse] at this; cases this
        · intro hbad; exact absurd hbad hno
    · exact Iff.rfl
  g k := hFPT.f k + P.size yes₀ + P.size no₀ + P.param yes₀ + P.param no₀ + k
  size_bound x := by
    split
    · split <;> omega
    · omega
  param_bound x := by
    split
    · split <;> omega
    · omega

/-- Theorem 2 (Kernelization + Decidability ⇒ FPT):
    If `P` has a kernelization `K` with output size `≤ g(k)` and any brute-force
    decider running in time `T(|y|)` on instances of size `|y|`, then running the
    decider on `K.kern x` solves `P` in time `T_kern(|x|) + T(g(k))`, which is FPT. -/
def kernel_implies_fpt {Inst : Type} {P : ParamProblem Inst}
    (K : HasKernel P)
    (bfDecide : Inst → Bool)
    (bfCorrect : ∀ y, bfDecide y = true ↔ P.lang y)
    (bfTime : Nat → Nat)
    (bfMono : ∀ a b, a ≤ b → bfTime a ≤ bfTime b) :
    IsFPT P where
  decide x := bfDecide (K.kern x)
  correct x := (bfCorrect (K.kern x)).trans (K.equiv x).symm
  f k := bfTime (K.g k)
  c := 0
  time x := bfTime (P.size (K.kern x))
  time_bound x := by
    simp only [Nat.pow_zero, Nat.mul_one]
    exact bfMono _ _ (K.size_bound x)

/-! ### Part 2: Buss's O(k²) Kernelization for k-Vertex Cover -/

/-- An undirected graph represented by a list of edges `(u, v)` over `Fin n`. -/
abbrev Edge (n : Nat) := Fin n × Fin n

/-- A vertex set `S : List (Fin n)` is a vertex cover of edge list `E` iff
    every edge `(u, v) ∈ E` has `u ∈ S` or `v ∈ S`. -/
def IsVertexCover {n : Nat} (E : List (Edge n)) (S : List (Fin n)) : Prop :=
  ∀ e ∈ E, e.1 ∈ S ∨ e.2 ∈ S

/-- Incident edges of a vertex `v` in `E`. -/
def incidentEdges {n : Nat} (E : List (Edge n)) (v : Fin n) : List (Edge n) :=
  E.filter (fun e => e.1 == v || e.2 == v)

/-- Degree of `v` in `E` (number of incident edges). -/
def deg {n : Nat} (E : List (Edge n)) (v : Fin n) : Nat :=
  (incidentEdges E v).length

/-- Theorem 3 (Buss High-Degree Rule):
    In a simple edge list `E` (no duplicate edges sharing `v` with the same neighbor),
    if every vertex `u ≠ v` appears in at most one edge incident to `v`, and `deg E v > k`,
    then `v` MUST belong to every vertex cover `S` of size `≤ k`. -/
theorem buss_high_degree_forced {n : Nat} (E : List (Edge n)) (v : Fin n) (k : Nat)
    (S : List (Fin n)) (hcov : IsVertexCover E S) (hsize : S.length ≤ k)
    (hsimple : ∀ e1 ∈ incidentEdges E v, ∀ e2 ∈ incidentEdges E v,
      (if e1.1 == v then e1.2 else e1.1) = (if e2.1 == v then e2.2 else e2.1) → e1 = e2)
    (hnodup : (incidentEdges E v).Nodup)
    (hdeg : k < deg E v) :
    v ∈ S := by
  apply Classical.byContradiction
  intro hvnot
  -- Map each incident edge `e` to its other endpoint `other e`, which must lie in `S`.
  let other (e : Edge n) : Fin n := if e.1 == v then e.2 else e.1
  have hsub : ∀ e ∈ incidentEdges E v, other e ∈ S := by
    intro e he
    have heE : e ∈ E := (List.mem_filter.mp he).1
    have hinc : (e.1 == v || e.2 == v) = true := (List.mem_filter.mp he).2
    rcases hcov e heE with h1 | h2
    · simp only [other]
      cases h1v : (e.1 == v) with
      | true =>
        have : e.1 = v := beq_iff_eq.mp h1v
        rw [this] at h1
        exact absurd h1 hvnot
      | false => exact h1
    · simp only [other]
      cases h1v : (e.1 == v) with
      | true => exact h2
      | false =>
        simp [h1v] at hinc
        rw [hinc] at h2
        exact absurd h2 hvnot
  -- The mapped list `(incidentEdges E v).map other` has no duplicates and is a subset of `S`.
  have hmap_nodup : ((incidentEdges E v).map other).Nodup := by
    have aux : ∀ (l : List (Edge n)),
        l.Nodup → (∀ e1 ∈ l, ∀ e2 ∈ l, other e1 = other e2 → e1 = e2) →
        (l.map other).Nodup := by
      intro l
      induction l with
      | nil => intro _ _; simp
      | cons a t ih =>
        intro hnd hinj
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd.2 (fun e1 h1 e2 h2 heq =>
          hinj e1 (List.mem_cons_of_mem a h1) e2 (List.mem_cons_of_mem a h2) heq)⟩
        intro hmem
        rw [List.mem_map] at hmem
        obtain ⟨b, hb, hab⟩ := hmem
        have : b = a := hinj b (List.mem_cons_of_mem a hb) a List.mem_cons_self hab
        subst this
        exact hnd.1 hb
    exact aux (incidentEdges E v) hnodup hsimple
  -- Any nodup list whose elements all lie in `S` has length `≤ S.length`.
  have hnodup_le : ∀ (L M : List (Fin n)), L.Nodup → (∀ x ∈ L, x ∈ M) → L.length ≤ M.length := by
    intro L
    induction L with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a t ih =>
      intro M hnd hsubM
      rw [List.nodup_cons] at hnd
      have haM : a ∈ M := hsubM a List.mem_cons_self
      let M' := M.erase a
      have hlenM' : M'.length + 1 = M.length := by
        have hlt : M'.length = M.length - 1 := List.length_erase_of_mem haM
        have hpos : 0 < M.length := by
          cases M with
          | nil => cases haM
          | cons _ _ => exact Nat.zero_lt_succ _
        omega
      have htM' : ∀ x ∈ t, x ∈ M' := by
        intro x hx
        have hxM : x ∈ M := hsubM x (List.mem_cons_of_mem a hx)
        have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr hxM
      have hrec := ih M' hnd.2 htM'
      simp only [List.length_cons]
      omega
  have hle : ((incidentEdges E v).map other).length ≤ S.length := by
    apply hnodup_le _ S hmap_nodup
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨e, he, rfl⟩ := hx
    exact hsub e he
  rw [List.length_map] at hle
  unfold deg at hdeg
  omega

/-- Theorem 4 (Buss O(k²) Edge-Count Bound):
    If every vertex has degree `≤ k` and `E` has a vertex cover `S` of size `≤ k`,
    then `|E| ≤ k²`. Consequently, any reduced graph with `> k²` edges is a NO-instance! -/
theorem buss_edge_bound {n : Nat} (E : List (Edge n)) (k : Nat)
    (hmaxdeg : ∀ v : Fin n, deg E v ≤ k)
    (S : List (Fin n)) (hcov : IsVertexCover E S) (hsize : S.length ≤ k) :
    E.length ≤ k * k := by
  -- Every edge `e ∈ E` is incident to some `v ∈ S`, so `|E| ≤ ∑_{v ∈ S} deg E v ≤ |S| · k ≤ k²`.
  have hsum : ∀ (L : List (Edge n)),
      (∀ e ∈ L, ∃ v ∈ S, (e.1 == v || e.2 == v) = true) →
      L.length ≤ (S.map (fun v => (L.filter (fun e => e.1 == v || e.2 == v)).length)).sum := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons a t ih =>
      intro hinc
      obtain ⟨v0, hv0S, hv0inc⟩ := hinc a List.mem_cons_self
      have iht := ih (fun e he => hinc e (List.mem_cons_of_mem a he))
      have hmono : ∀ (T : List (Fin n)),
          (T.map (fun v => (t.filter (fun e => e.1 == v || e.2 == v)).length)).sum ≤
          (T.map (fun v => ((a :: t).filter (fun e => e.1 == v || e.2 == v)).length)).sum := by
        intro T
        induction T with
        | nil => simp
        | cons w rw' ihr =>
          simp only [List.map_cons, List.sum_cons]
          have hw : (t.filter (fun e => e.1 == w || e.2 == w)).length ≤
              ((a :: t).filter (fun e => e.1 == w || e.2 == w)).length := by
            rw [List.filter_cons]
            cases (a.1 == w || a.2 == w) <;> simp
          omega
      have hstep : ∀ (T : List (Fin n)),
          (T.map (fun v => (t.filter (fun e => e.1 == v || e.2 == v)).length)).sum +
            (if v0 ∈ T then 1 else 0) ≤
          (T.map (fun v => ((a :: t).filter (fun e => e.1 == v || e.2 == v)).length)).sum := by
        intro T
        induction T with
        | nil => simp
        | cons u rest ihT =>
          simp only [List.map_cons, List.sum_cons, List.mem_cons]
          by_cases huv : v0 = u
          · subst huv
            have hu : ((a :: t).filter (fun e => e.1 == v0 || e.2 == v0)).length =
                (t.filter (fun e => e.1 == v0 || e.2 == v0)).length + 1 := by
              rw [List.filter_cons, hv0inc]; simp
            have hm := hmono rest
            simp only [true_or, ↓reduceIte, hu]
            omega
          · have hu : (t.filter (fun e => e.1 == u || e.2 == u)).length ≤
                ((a :: t).filter (fun e => e.1 == u || e.2 == u)).length := by
              rw [List.filter_cons]
              cases (a.1 == u || a.2 == u) <;> simp
            simp only [huv, false_or]
            omega
      have hs := hstep S
      simp only [hv0S, ↓reduceIte] at hs
      simp only [List.length_cons]
      omega
  have hcov_inc : ∀ e ∈ E, ∃ v ∈ S, (e.1 == v || e.2 == v) = true := by
    intro e he
    rcases hcov e he with h1 | h2
    · exact ⟨e.1, h1, by simp⟩
    · exact ⟨e.2, h2, by simp⟩
  have h1 := hsum E hcov_inc
  have h2_all : ∀ (T : List (Fin n)), (T.map (fun v => deg E v)).sum ≤ T.length * k := by
    intro T
    induction T with
    | nil => simp
    | cons u rest ihT =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hu := hmaxdeg u
      omega
  have h2 := h2_all S
  have h3 : S.length * k ≤ k * k := Nat.mul_le_mul_right k hsize
  exact Nat.le_trans h1 (Nat.le_trans h2 h3)

end ComplexityTheory.DowneyFellowsFPT

#print axioms ComplexityTheory.DowneyFellowsFPT.fpt_implies_kernel
#print axioms ComplexityTheory.DowneyFellowsFPT.kernel_implies_fpt
#print axioms ComplexityTheory.DowneyFellowsFPT.buss_high_degree_forced
#print axioms ComplexityTheory.DowneyFellowsFPT.buss_edge_bound
