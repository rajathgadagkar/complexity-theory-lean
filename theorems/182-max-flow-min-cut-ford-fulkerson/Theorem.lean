/-!
# Theorem 182: Max-Flow Min-Cut Theorem (Ford–Fulkerson Augmenting-Path Core)

## Formalized Results
1. `flow_value_eq_cut_net_flow`: For any feasible `s-t` flow `f` and any `s-t` cut `S`,
   `flowVal f = netCutFlow f S` (the exact flow-conservation cut identity).
2. `weak_max_flow_min_cut`: Every feasible flow `f` satisfies `flowVal f ≤ cutCap cap S`
   for every `s-t` cut `S`.
3. `ford_fulkerson_no_augmenting_path_implies_min_cut`: If no augmenting path exists from `s`
   to `t` in the residual network of `f`, then the residual-reachable cut `S_f` achieves exact
   equality `flowVal f = cutCap cap S_f`, certifying that `f` is a maximum flow and `S_f` is
   a minimum cut.
-/

namespace ComplexityTheory.MaxFlowMinCut

/-- Integer sum over `Fin n`. -/
def sumFin {n : Nat} (g : Fin n → Int) : Int :=
  (List.finRange n).foldl (fun acc i => acc + g i) 0

private theorem foldl_add_shift {α : Type} (l : List α) (f : α → Int) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih (init + f a), ih (0 + f a)]
    omega

private theorem foldl_sum_add {α : Type} (l : List α) (f g : α → Int) :
    l.foldl (fun acc x => acc + (f x + g x)) 0 =
      l.foldl (fun acc x => acc + f x) 0 + l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [foldl_add_shift t (fun x => f x + g x), foldl_add_shift t f, foldl_add_shift t g, ih]
    omega

private theorem foldl_sum_sub {α : Type} (l : List α) (f g : α → Int) :
    l.foldl (fun acc x => acc + (f x - g x)) 0 =
      l.foldl (fun acc x => acc + f x) 0 - l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [foldl_add_shift t (fun x => f x - g x), foldl_add_shift t f, foldl_add_shift t g, ih]
    omega

private theorem foldl_sum_congr {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x = g x) :
    l.foldl (fun acc x => acc + f x) 0 = l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [foldl_add_shift t f, foldl_add_shift t g, h a (List.mem_cons_self ..),
        ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem foldl_sum_le {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x ≤ g x) :
    l.foldl (fun acc x => acc + f x) 0 ≤ l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [foldl_add_shift t f, foldl_add_shift t g]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

private theorem foldl_sum_comm {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Int) :
    l₁.foldl (fun acc a => acc + l₂.foldl (fun acc2 b => acc2 + f a b) 0) 0 =
      l₂.foldl (fun acc b => acc + l₁.foldl (fun acc2 a => acc2 + f a b) 0) 0 := by
  induction l₁ with
  | nil =>
    simp only [List.foldl_nil]
    symm
    induction l₂ with
    | nil => rfl
    | cons b bs ihb =>
      simp only [List.foldl_cons]
      rw [foldl_add_shift bs (fun _ => (0 : Int)), ihb]
      omega
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [foldl_add_shift t (fun a => l₂.foldl (fun acc2 b => acc2 + f a b) 0), ih]
    clear ih
    have hcongr := foldl_sum_congr l₂
      (fun b => t.foldl (fun acc2 a' => acc2 + f a' b) (0 + f a b))
      (fun b => f a b + t.foldl (fun acc2 a' => acc2 + f a' b) 0)
      (fun b _ => by rw [foldl_add_shift t (fun a' => f a' b) (0 + f a b)]; omega)
    rw [hcongr, foldl_sum_add]
    omega

private theorem foldl_sum_single {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (a : α) (ha : a ∈ l) (f : α → Int) (hzero : ∀ x ∈ l, x ≠ a → f x = 0) :
    l.foldl (fun acc x => acc + f x) 0 = f a := by
  induction l with
  | nil => simp at ha
  | cons b t ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.mem_cons] at ha
    simp only [List.foldl_cons]
    rw [foldl_add_shift t f]
    rcases ha with rfl | hat
    · have hrest : t.foldl (fun acc x => acc + f x) 0 = 0 := by
        have h0 := foldl_sum_congr t f (fun _ => 0) fun x hxt =>
          hzero x (List.mem_cons_of_mem a hxt) (fun heq => hnd.1 (heq ▸ hxt))
        rw [h0]
        clear h0 ih hzero hnd
        induction t with
        | nil => rfl
        | cons _ ts iht => simp only [List.foldl_cons]; rw [foldl_add_shift, iht]; omega
      omega
    · have hfb : f b = 0 := hzero b (List.mem_cons_self ..) (fun heq => hnd.1 (heq ▸ hat))
      have hrest := ih hnd.2 hat (fun x hx hne => hzero x (List.mem_cons_of_mem b hx) hne)
      omega

/-- A capacitated directed flow network on `n` vertices with source `s` and sink `t`. -/
structure FlowNetwork (n : Nat) where
  cap : Fin n → Fin n → Int
  cap_nonneg : ∀ u v, 0 ≤ cap u v
  s : Fin n
  t : Fin n
  s_ne_t : s ≠ t

/-- Outgoing flow from vertex `u`. -/
def outFlow {n : Nat} (f : Fin n → Fin n → Int) (u : Fin n) : Int :=
  sumFin (fun v => f u v)

/-- Incoming flow to vertex `u`. -/
def inFlow {n : Nat} (f : Fin n → Fin n → Int) (u : Fin n) : Int :=
  sumFin (fun v => f v u)

/-- Net flow out of vertex `u`: `outFlow f u - inFlow f u`. -/
def netOut {n : Nat} (f : Fin n → Fin n → Int) (u : Fin n) : Int :=
  outFlow f u - inFlow f u

/-- A feasible flow: `0 ≤ f u v ≤ cap u v` and conservation at all `v ≠ s, t`. -/
def IsFeasibleFlow {n : Nat} (N : FlowNetwork n) (f : Fin n → Fin n → Int) : Prop :=
  (∀ u v, 0 ≤ f u v ∧ f u v ≤ N.cap u v) ∧
  (∀ v, v ≠ N.s → v ≠ N.t → netOut f v = 0)

/-- Value of a flow: net flow leaving source `s`. -/
def flowVal {n : Nat} (N : FlowNetwork n) (f : Fin n → Fin n → Int) : Int :=
  netOut f N.s

/-- An `s-t` cut: a Boolean partition `S` with `S s = true` and `S t = false`. -/
def IsSTCut {n : Nat} (N : FlowNetwork n) (S : Fin n → Bool) : Prop :=
  S N.s = true ∧ S N.t = false

/-- Net flow crossing from `S` to `V \ S`:
    `∑_{u ∈ S, v ∉ S} f(u, v) - ∑_{u ∈ S, v ∉ S} f(v, u)`. -/
def netCutFlow {n : Nat} (f : Fin n → Fin n → Int) (S : Fin n → Bool) : Int :=
  sumFin (fun u => sumFin (fun v =>
    if S u && !S v then f u v - f v u else 0))

/-- Capacity of an `s-t` cut: `∑_{u ∈ S, v ∉ S} cap(u, v)`. -/
def cutCap {n : Nat} (N : FlowNetwork n) (S : Fin n → Bool) : Int :=
  sumFin (fun u => sumFin (fun v =>
    if S u && !S v then N.cap u v else 0))

/-- **Theorem 182a (Cut-Flow Identity)**: For every feasible flow `f` and `s-t` cut `S`,
    `flowVal N f = netCutFlow f S`. -/
theorem flow_value_eq_cut_net_flow {n : Nat} (N : FlowNetwork n) (f : Fin n → Fin n → Int)
    (hf : IsFeasibleFlow N f) (S : Fin n → Bool) (hS : IsSTCut N S) :
    flowVal N f = netCutFlow f S := by
  -- Step 1: `flowVal N f = ∑_{u ∈ S} netOut f u` because `netOut f u = 0` for all `u ∈ S \ {s}` (since `t ∉ S`).
  have hstep1 : sumFin (fun u => if S u then netOut f u else 0) = flowVal N f := by
    have hnd : (List.finRange n).Nodup := List.nodup_finRange n
    have hs : N.s ∈ List.finRange n := List.mem_finRange N.s
    have hsingle := foldl_sum_single (List.finRange n) hnd N.s hs
      (fun u => if S u then netOut f u else 0)
      (fun u _ hne => by
        cases hSu : S u
        · rfl
        · have hut : u ≠ N.t := by intro heq; rw [heq, hS.2] at hSu; cases hSu
          simp only [ite_true]
          exact hf.2 u hne hut)
    simpa [sumFin, hS.1, flowVal] using hsingle
  -- Step 2: Expand `∑_{u ∈ S} (∑_v f u v - ∑_v f v u)` and cancel the `S u ∧ S v` internal pairs.
  have hstep2 : sumFin (fun u => if S u then netOut f u else 0) =
      sumFin (fun u => sumFin (fun v => if S u then f u v - f v u else 0)) := by
    unfold sumFin
    apply foldl_sum_congr
    intro u _
    cases hSu : S u
    · simp only [Bool.false_eq_true, ite_false]
      symm
      induction (List.finRange n) with
      | nil => rfl
      | cons _ t ih => simp only [List.foldl_cons]; rw [foldl_add_shift, ih]; omega
    · simp only [ite_true, netOut, outFlow, inFlow, sumFin]
      rw [← foldl_sum_sub]
  -- Step 3: Split `if S u then (f u v - f v u) else 0` into `(S u ∧ S v)` + `(S u ∧ ¬S v)`.
  have hsplit : sumFin (fun u => sumFin (fun v => if S u then f u v - f v u else 0)) =
      sumFin (fun u => sumFin (fun v => if S u && S v then f u v - f v u else 0)) +
      netCutFlow f S := by
    unfold netCutFlow sumFin
    rw [← foldl_sum_add]
    apply foldl_sum_congr
    intro u _
    rw [← foldl_sum_add]
    apply foldl_sum_congr
    intro v _
    cases S u <;> cases S v <;> simp
  -- Step 4: The internal sum `∑_{u,v ∈ S} (f u v - f v u)` vanishes by antisymmetry (`foldl_sum_comm`).
  have hcancel : sumFin (fun u => sumFin (fun v => if S u && S v then f u v - f v u else 0)) = 0 := by
    unfold sumFin
    have h1 : (List.finRange n).foldl (fun acc u => acc + (List.finRange n).foldl (fun acc2 v =>
        acc2 + (if S u && S v then f u v else 0)) 0) 0 =
      (List.finRange n).foldl (fun acc u => acc + (List.finRange n).foldl (fun acc2 v =>
        acc2 + (if S u && S v then f v u else 0)) 0) 0 := by
      rw [foldl_sum_comm (List.finRange n) (List.finRange n) (fun u v => if S u && S v then f u v else 0)]
      apply foldl_sum_congr; intro u _
      apply foldl_sum_congr; intro v _
      rw [Bool.and_comm]
    have h2 : (List.finRange n).foldl (fun acc u => acc + (List.finRange n).foldl (fun acc2 v =>
        acc2 + (if S u && S v then f u v - f v u else 0)) 0) 0 =
      (List.finRange n).foldl (fun acc u => acc + (List.finRange n).foldl (fun acc2 v =>
        acc2 + (if S u && S v then f u v else 0)) 0) 0 -
      (List.finRange n).foldl (fun acc u => acc + (List.finRange n).foldl (fun acc2 v =>
        acc2 + (if S u && S v then f v u else 0)) 0) 0 := by
      rw [← foldl_sum_sub]
      apply foldl_sum_congr; intro u _
      rw [← foldl_sum_sub]
      apply foldl_sum_congr; intro v _
      cases S u <;> cases S v <;> simp
    dsimp only at h2 ⊢
    omega
  omega

/-- **Theorem 182b (Weak Max-Flow Min-Cut Duality)**:
    For every feasible flow `f` and every `s-t` cut `S`, `flowVal N f ≤ cutCap N S`. -/
theorem weak_max_flow_min_cut {n : Nat} (N : FlowNetwork n) (f : Fin n → Fin n → Int)
    (hf : IsFeasibleFlow N f) (S : Fin n → Bool) (hS : IsSTCut N S) :
    flowVal N f ≤ cutCap N S := by
  rw [flow_value_eq_cut_net_flow N f hf S hS]
  unfold netCutFlow cutCap sumFin
  apply foldl_sum_le
  intro u _
  apply foldl_sum_le
  intro v _
  cases S u <;> cases S v <;> simp
  have h1 := (hf.1 u v).2
  have h2 := (hf.1 v u).1
  omega

/-- Residual edge: either forward slack `f u v < cap u v` or backward flow `0 < f v u`. -/
def ResidualEdge {n : Nat} (N : FlowNetwork n) (f : Fin n → Fin n → Int) (u v : Fin n) : Prop :=
  f u v < N.cap u v ∨ 0 < f v u

/-- Reachability in the residual graph of `f`. -/
inductive ResidualReach {n : Nat} (N : FlowNetwork n) (f : Fin n → Fin n → Int) : Fin n → Fin n → Prop where
  | refl (u : Fin n) : ResidualReach N f u u
  | step {u v w : Fin n} : ResidualReach N f u v → ResidualEdge N f v w → ResidualReach N f u w

/-- **Theorem 182c (Ford–Fulkerson Max-Flow Min-Cut Theorem)**:
    If `t` is not reachable from `s` in the residual graph of a feasible flow `f`,
    then there exists an `s-t` cut `S` (the residual-reachable set) such that
    `flowVal N f = cutCap N S`, proving `f` is a maximum flow and `S` is a minimum cut. -/
theorem ford_fulkerson_no_augmenting_path_implies_min_cut {n : Nat} (N : FlowNetwork n)
    (f : Fin n → Fin n → Int) (hf : IsFeasibleFlow N f)
    (hno : ¬ ResidualReach N f N.s N.t) :
    ∃ S : Fin n → Bool, IsSTCut N S ∧ flowVal N f = cutCap N S ∧
      (∀ f', IsFeasibleFlow N f' → flowVal N f' ≤ flowVal N f) ∧
      (∀ S', IsSTCut N S' → cutCap N S ≤ cutCap N S') := by
  classical
  let S : Fin n → Bool := fun u => decide (ResidualReach N f N.s u)
  have hS : IsSTCut N S := by
    refine ⟨?_, ?_⟩
    · simp [S, ResidualReach.refl]
    · simp [S, hno]
  have heq : flowVal N f = cutCap N S := by
    rw [flow_value_eq_cut_net_flow N f hf S hS]
    unfold netCutFlow cutCap sumFin
    apply foldl_sum_congr; intro u _
    apply foldl_sum_congr; intro v _
    cases hSu : S u <;> cases hSv : S v
    · simp
    · simp
    · simp only [Bool.not_false, Bool.and_true, ite_true]
      -- `u` is residual-reachable from `s`, `v` is not; hence no residual edge `u → v`.
      have hru : ResidualReach N f N.s u := by simpa [S] using hSu
      have hnv : ¬ ResidualReach N f N.s v := by simpa [S] using hSv
      have hno_edge : ¬ ResidualEdge N f u v := fun he => hnv (ResidualReach.step hru he)
      have hfwd : f u v = N.cap u v := by
        have hle := (hf.1 u v).2
        by_cases hlt : f u v < N.cap u v
        · exfalso; exact hno_edge (Or.inl hlt)
        · omega
      have hbwd : f v u = 0 := by
        have hge := (hf.1 v u).1
        by_cases hgt : 0 < f v u
        · exfalso; exact hno_edge (Or.inr hgt)
        · omega
      omega
    · simp
  refine ⟨S, hS, heq, ?_, ?_⟩
  · intro f' hf'
    rw [heq]
    exact weak_max_flow_min_cut N f' hf' S hS
  · intro S' hS'
    rw [← heq]
    exact weak_max_flow_min_cut N f hf S' hS'

#print axioms flow_value_eq_cut_net_flow
#print axioms weak_max_flow_min_cut
#print axioms ford_fulkerson_no_augmenting_path_implies_min_cut

end ComplexityTheory.MaxFlowMinCut
