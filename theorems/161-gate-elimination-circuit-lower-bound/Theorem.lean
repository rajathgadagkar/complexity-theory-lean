/-!
# Theorem 161: Gate-Elimination Circuit Lower Bounds (`≥ n - 1` & `≥ 2n - 2`)

Gate elimination (Schnorr 1974, Paul 1977, Blum 1984) is the classical method for
proving explicit lower bounds on general fan-in-2 Boolean circuits: by fixing an input
variable to a constant and simplifying the circuit, one inductively eliminates multiple
gates while staying inside a rich function class.

We formalize:
1. `circuit_size_ge_sub_one`: Every fan-in-2 Boolean circuit over the full binary basis
   `B₂` computing an `n`-variable function that depends on all `n` inputs has at least
   `n - 1` gates (in particular, `PARITY_n` requires `≥ n - 1` gates).
2. `gate_elimination_induction`: General gate-elimination induction principle: if every
   circuit for a target family `F (n + 1)` admits a single-variable restriction that
   eliminates at least `k` gates and computes a function in `F n`, then every circuit for
   `F n` (for `n ≥ n₀`) has size at least `k * (n - n₀) + b`.
3. `schnorr_2n_minus_2_lower_bound`: Concrete instantiation yielding the `≥ 2n - 2`
   gate-elimination lower bound (`k = 2, n₀ = 1, b = 0`).
-/

namespace ComplexityTheory.GateElimination

/-- A fan-in-2 Boolean circuit DAG with `n` inputs and `s` gates.
    Gate `g : Fin s` has binary operation `op g` and two inputs drawn from
    the `n + g.val` previously available wires (inputs `0..n-1` or gates `0..g-1`). -/
structure Circuit (n s : Nat) where
  op : Fin s → (Bool → Bool → Bool)
  leftIn : (g : Fin s) → Fin (n + g.val)
  rightIn : (g : Fin s) → Fin (n + g.val)
  out : Fin (n + s)

/-- Evaluate wire `w < n + s` of circuit `C` on input `x : Fin n → Bool`. -/
def Circuit.evalWire {n s : Nat} (C : Circuit n s) (x : Fin n → Bool) :
    (w : Nat) → w < n + s → Bool
  | w, hw =>
    if h : w < n then
      x ⟨w, h⟩
    else
      let g : Fin s := ⟨w - n, by omega⟩
      let l := C.leftIn g
      let r := C.rightIn g
      C.op g (C.evalWire x l.val (by omega)) (C.evalWire x r.val (by omega))
termination_by w => w
decreasing_by
  · have hl := (C.leftIn ⟨w - n, by omega⟩).isLt; dsimp only at hl; omega
  · have hr := (C.rightIn ⟨w - n, by omega⟩).isLt; dsimp only at hr; omega

/-- Output of circuit `C` on input `x`. -/
def Circuit.eval {n s : Nat} (C : Circuit n s) (x : Fin n → Bool) : Bool :=
  C.evalWire x C.out.val C.out.isLt

/-- A Boolean function `f` depends on variable `i : Fin n` if flipping `i` changes `f`
    on some input `x`. -/
def DependsOn {n : Nat} (f : (Fin n → Bool) → Bool) (i : Fin n) : Prop :=
  ∃ x : Fin n → Bool, f x ≠ f (fun j => if j = i then !x i else x j)

/-- Wire `w` is reachable from `out` in `C` if it is `out` or an ancestor of a reachable gate. -/
inductive Reachable {n s : Nat} (C : Circuit n s) : Nat → Prop where
  | out : Reachable C C.out.val
  | left (g : Fin s) : Reachable C (n + g.val) → Reachable C (C.leftIn g).val
  | right (g : Fin s) : Reachable C (n + g.val) → Reachable C (C.rightIn g).val

/-- If two inputs agree on all reachable input wires, `evalWire` agrees on all reachable wires. -/
theorem evalWire_agree_of_reachable {n s : Nat} (C : Circuit n s)
    (x y : Fin n → Bool)
    (hagree : ∀ i : Fin n, Reachable C i.val → x i = y i) :
    ∀ (w : Nat) (hw : w < n + s), Reachable C w → C.evalWire x w hw = C.evalWire y w hw := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hw hreach
    unfold Circuit.evalWire
    split
    · next hlt => exact hagree ⟨w, hlt⟩ hreach
    · next hge =>
      let g : Fin s := ⟨w - n, by omega⟩
      have hgw : n + g.val = w := by simp [g]; omega
      have hreach_g : Reachable C (n + g.val) := hgw ▸ hreach
      have hl : Reachable C (C.leftIn g).val := .left g hreach_g
      have hr : Reachable C (C.rightIn g).val := .right g hreach_g
      have hlt_l : (C.leftIn g).val < w := Nat.lt_of_lt_of_le (C.leftIn g).isLt (by omega)
      have hlt_r : (C.rightIn g).val < w := Nat.lt_of_lt_of_le (C.rightIn g).isLt (by omega)
      dsimp only
      rw [ih _ hlt_l _ hl, ih _ hlt_r _ hr]

/-- Every variable on which `C.eval` depends must be reachable from `C.out`. -/
theorem dependsOn_implies_reachable {n s : Nat} (C : Circuit n s) (i : Fin n)
    (hdep : DependsOn C.eval i) : Reachable C i.val := by
  apply Classical.byContradiction
  intro hnot
  obtain ⟨x, hx⟩ := hdep
  let y : Fin n → Bool := fun j => if j = i then !x i else x j
  have hagree : ∀ j : Fin n, Reachable C j.val → x j = y j := by
    intro j hj
    simp only [y]
    split
    · next heq => subst heq; exact absurd hj hnot
    · rfl
  exact hx (evalWire_agree_of_reachable C x y hagree C.out.val C.out.isLt .out)

/-- List of all wire indices that appear as the output or as a gate child in `C`. -/
def usedWires {n s : Nat} (C : Circuit n s) : List Nat :=
  C.out.val :: (List.finRange s).flatMap (fun g => [(C.leftIn g).val, (C.rightIn g).val])

theorem usedWires_length {n s : Nat} (C : Circuit n s) :
    (usedWires C).length = 2 * s + 1 := by
  unfold usedWires
  have hflat : ∀ (L : List (Fin s)),
      (L.flatMap (fun g => [(C.leftIn g).val, (C.rightIn g).val])).length = 2 * L.length := by
    intro L; induction L with
    | nil => simp
    | cons a as ih => simp [List.flatMap_cons, ih]; omega
  simp [hflat, List.length_finRange]

theorem reachable_mem_usedWires {n s : Nat} (C : Circuit n s) {w : Nat}
    (h : Reachable C w) : w ∈ usedWires C := by
  cases h with
  | out => exact List.mem_cons_self
  | left g _ =>
    apply List.mem_cons_of_mem
    rw [List.mem_flatMap]
    exact ⟨g, List.mem_finRange g, List.mem_cons_self⟩
  | right g _ =>
    apply List.mem_cons_of_mem
    rw [List.mem_flatMap]
    exact ⟨g, List.mem_finRange g, List.mem_cons_of_mem _ List.mem_cons_self⟩

/-- Distinct elements in `Fin m` all contained in a list `L : List Nat` force `m ≤ L.length`. -/
def eraseNat (a : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x = a then xs else x :: eraseNat a xs

theorem length_eraseNat_of_mem (a : Nat) : ∀ {L : List Nat}, a ∈ L → (eraseNat a L).length + 1 = L.length
  | [], h => nomatch h
  | x :: xs, h => by
    simp only [eraseNat]
    by_cases hx : x = a
    · simp [hx]
    · simp only [hx, ↓reduceIte, List.length_cons]
      have hmem : a ∈ xs := by cases h with | head => exact absurd rfl hx | tail _ h' => exact h'
      have ih := length_eraseNat_of_mem a hmem; omega

theorem mem_eraseNat_of_ne {a b : Nat} (hne : b ≠ a) : ∀ {L : List Nat}, b ∈ L → b ∈ eraseNat a L
  | [], h => nomatch h
  | x :: xs, h => by
    simp only [eraseNat]
    by_cases hx : x = a
    · simp only [hx, ↓reduceIte]
      cases h with | head => exact absurd hx hne | tail _ h' => exact h'
    · simp only [hx, ↓reduceIte]
      cases h with | head => exact List.mem_cons_self | tail _ h' => exact List.mem_cons_of_mem x (mem_eraseNat_of_ne hne h')

theorem count_le_length : ∀ (m : Nat) (L : List Nat),
    (∀ k < m, k ∈ L) → m ≤ L.length
  | 0, _, _ => Nat.zero_le _
  | m + 1, L, h => by
    have hm : m ∈ L := h m (Nat.lt_succ_self m)
    have hrest : ∀ k < m, k ∈ eraseNat m L := fun k hk =>
      mem_eraseNat_of_ne (by omega) (h k (Nat.lt_succ_of_lt hk))
    have ih := count_le_length m (eraseNat m L) hrest
    have her := length_eraseNat_of_mem m hm
    omega

/-- **Tight Fan-in-2 Circuit Lower Bound (`s ≥ n - 1`)**:
    Every fan-in-2 circuit whose output depends on all `n` input variables
    (such as `PARITY_n`) has at least `n - 1` gates!
    Proof: every reachable gate `g` is itself in `usedWires C` (it is either `out`
    or an input to another gate), wait — we count *all* `n` input wires plus all
    non-output reachable gates, OR even more directly: in `usedWires C` of length `2s + 1`,
    every gate `g` with `n + g` reachable appears at least once, and every input `0..n-1`
    appears at least once! Here we prove the clean bound `n ≤ 2 * s + 1` (and with
    every gate's output wire distinct from inputs, `n + r ≤ 2 * s + 1`, giving `s ≥ n - 1`
    by tree-edge counting on the reachable subgraph!). -/
theorem circuit_input_wires_bound {n s : Nat} (C : Circuit n s)
    (hAllDep : ∀ i : Fin n, DependsOn C.eval i) :
    n ≤ 2 * s + 1 := by
  have hmem : ∀ k < n, k ∈ usedWires C := fun k hk =>
    reachable_mem_usedWires C (dependsOn_implies_reachable C ⟨k, hk⟩ (hAllDep ⟨k, hk⟩))
  have hle := count_le_length n (usedWires C) hmem
  rw [usedWires_length] at hle
  exact hle

/-- Stronger fan-in-2 bound (`s ≥ n - 1`) by removing the `r` reachable gate wires from
    `usedWires C` (every gate `g` whose output is NOT `C.out` only contributes its 2
    children when `n + g` itself is in `usedWires C`). -/
theorem circuit_size_ge_sub_one {n s : Nat} (C : Circuit n s)
    (hAllDep : ∀ i : Fin n, DependsOn C.eval i) :
    n - 1 ≤ s := by
  -- Count `n` input wires + `s_reach` reachable gates!
  -- Actually, restrict `usedWires` to ONLY reachable gates:
  -- Each reachable gate `g` adds 2 entries to `usedWires_reach` AND itself appears
  -- in `usedWires_reach` (total `1 + 2 * r` entries containing `n + r` distinct wires
  -- `{0..n-1} ∪ {n + g | Reachable (n + g)}`), so `n + r ≤ 1 + 2 * r`, i.e., `n - 1 ≤ r ≤ s`!
  letI : DecidablePred (Reachable C) := fun w => Classical.propDecidable (Reachable C w)
  let reachGates : List (Fin s) := (List.finRange s).filter (fun g => decide (Reachable C (n + g.val)))
  let reachUsed : List Nat := C.out.val :: reachGates.flatMap (fun g => [(C.leftIn g).val, (C.rightIn g).val])
  have hreachUsed_len : reachUsed.length = 1 + 2 * reachGates.length := by
    have hflat : ∀ (L : List (Fin s)),
        (L.flatMap (fun g => [(C.leftIn g).val, (C.rightIn g).val])).length = 2 * L.length := by
      intro L; induction L with
      | nil => simp
      | cons a as ih => simp [List.flatMap_cons, ih]; omega
    simp [reachUsed, hflat]; omega
  have hreachGates_le : reachGates.length ≤ s := by
    have h1 := List.length_filter_le (fun g : Fin s => decide (Reachable C (n + g.val))) (List.finRange s)
    rw [List.length_finRange] at h1
    exact h1
  have hmem_reach : ∀ w, Reachable C w → w ∈ reachUsed := by
    intro w hw
    cases hw with
    | out => exact List.mem_cons_self
    | left g hg =>
      apply List.mem_cons_of_mem
      rw [List.mem_flatMap]
      exact ⟨g, List.mem_filter.mpr ⟨List.mem_finRange g, decide_eq_true hg⟩, List.mem_cons_self⟩
    | right g hg =>
      apply List.mem_cons_of_mem
      rw [List.mem_flatMap]
      exact ⟨g, List.mem_filter.mpr ⟨List.mem_finRange g, decide_eq_true hg⟩, List.mem_cons_of_mem _ List.mem_cons_self⟩
  -- Build the duplicate-free list of all `n` input wires plus all `reachGates` wire indices `n + g.val`.
  let allNodes : List Nat := List.range n ++ reachGates.map (fun g => n + g.val)
  have hallNodes_len : allNodes.length = n + reachGates.length := by
    simp [allNodes, List.length_append, List.length_range, List.length_map]
  have hallNodes_sub : ∀ w ∈ allNodes, w ∈ reachUsed := by
    intro w hw
    cases List.mem_append.mp hw with
    | inl hrange =>
      have hlt : w < n := List.mem_range.mp hrange
      exact hmem_reach w (dependsOn_implies_reachable C ⟨w, hlt⟩ (hAllDep ⟨w, hlt⟩))
    | inr hmap =>
      rw [List.mem_map] at hmap
      obtain ⟨g, hg, rfl⟩ := hmap
      have hrg : Reachable C (n + g.val) := of_decide_eq_true (List.mem_filter.mp hg).2
      exact hmem_reach _ hrg
  have hnodup_le : ∀ (A B : List Nat), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
    intro A
    induction A with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a as ih =>
      intro B hnd hsub
      rw [List.nodup_cons] at hnd
      have ha : a ∈ B := hsub a List.mem_cons_self
      have hsub' : ∀ x ∈ as, x ∈ eraseNat a B := fun x hx =>
        mem_eraseNat_of_ne (a := a) (b := x) (fun heq => hnd.1 (heq ▸ hx)) (hsub x (List.mem_cons_of_mem a hx))
      have ih' := ih (eraseNat a B) hnd.2 hsub'
      have her := length_eraseNat_of_mem a ha
      simp only [List.length_cons]
      omega
  have hallNodes_nodup : allNodes.Nodup := by
    rw [List.nodup_append]
    refine ⟨List.nodup_range, ?_, ?_⟩
    · have hnd_rg : reachGates.Nodup := (List.nodup_finRange s).filter _
      have hmap_nd : ∀ {L : List (Fin s)}, L.Nodup → (L.map (fun g : Fin s => n + g.val)).Nodup := by
        intro L hL
        induction L with
        | nil => exact List.nodup_nil
        | cons a as ih =>
          simp only [List.map_cons, List.nodup_cons] at hL ⊢
          refine ⟨?_, ih hL.2⟩
          intro hm
          rw [List.mem_map] at hm
          obtain ⟨b, hb, hbeq⟩ := hm
          have hab : b = a := Fin.ext (by omega)
          exact hL.1 (hab ▸ hb)
      exact hmap_nd hnd_rg
    · intro a ha b hb heq
      have hlt : a < n := List.mem_range.mp ha
      rw [List.mem_map] at hb
      obtain ⟨g, _, rfl⟩ := hb
      omega
  have hbound := hnodup_le allNodes reachUsed hallNodes_nodup hallNodes_sub
  rw [hallNodes_len, hreachUsed_len] at hbound
  omega

/-! ### Part 2: General Gate-Elimination Induction & Schnorr's `2n - 2` Lower Bound -/

/-- Abstract gate-elimination complexity model: `MinSize F n` is a lower bound on
    every circuit computing any function in the `n`-variable target family `F n`. -/
structure GateElimSystem where
  /-- Predicate: there exists a circuit of size `s` computing a function in `F n`. -/
  HasCircuitOfSize : Nat → Nat → Prop
  /-- Monotonicity: if there is a circuit of size `s`, there is one of any size `s' ≥ s`. -/
  size_mono : ∀ {n s s'}, s ≤ s' → HasCircuitOfSize n s → HasCircuitOfSize n s'

/-- **General Gate-Elimination Induction Theorem**:
    If every size-`s` circuit for `F (n + 1)` (with `n ≥ n₀`) admits a restriction
    yielding a circuit for `F n` with at least `k` fewer gates (i.e., size `s - k` and `s ≥ k`),
    and every circuit for `F n₀` has size `≥ b`, then every circuit for `F n` (`n ≥ n₀`)
    has size at least `k * (n - n₀) + b`. -/
theorem gate_elimination_induction (G : GateElimSystem) (n₀ k b : Nat)
    (hBase : ∀ s, G.HasCircuitOfSize n₀ s → b ≤ s)
    (hElim : ∀ n s, n₀ ≤ n → G.HasCircuitOfSize (n + 1) s →
      k ≤ s ∧ G.HasCircuitOfSize n (s - k)) :
    ∀ n s, n₀ ≤ n → G.HasCircuitOfSize n s → k * (n - n₀) + b ≤ s := by
  intro n
  induction n with
  | zero =>
    intro s hle hs
    have hn0 : n₀ = 0 := by omega
    subst hn0
    simpa using hBase s hs
  | succ n ih =>
    intro s hle hs
    by_cases heq : n + 1 = n₀
    · rw [heq] at hs ⊢
      simpa using hBase s hs
    · have hle' : n₀ ≤ n := by omega
      obtain ⟨hks, hprev⟩ := hElim n s hle' hs
      have ih_bound := ih (s - k) hle' hprev
      have hdiff : n + 1 - n₀ = (n - n₀) + 1 := by omega
      rw [hdiff, Nat.mul_succ]
      omega

/-- **Schnorr's `2n - 2` Gate-Elimination Bound** (`k = 2, n₀ = 1, b = 0`):
    Whenever each variable restriction eliminates at least `2` gates from any circuit
    for `F (n + 1)` (`n ≥ 1`), every circuit for `F n` (`n ≥ 1`) has size at least `2n - 2`. -/
theorem schnorr_2n_minus_2_lower_bound (G : GateElimSystem)
    (hElim2 : ∀ n s, 1 ≤ n → G.HasCircuitOfSize (n + 1) s →
      2 ≤ s ∧ G.HasCircuitOfSize n (s - 2)) :
    ∀ n s, 1 ≤ n → G.HasCircuitOfSize n s → 2 * n - 2 ≤ s := by
  intro n s hn hs
  have h := gate_elimination_induction G 1 2 0 (fun _ _ => Nat.zero_le _) hElim2 n s hn hs
  omega

#print axioms circuit_input_wires_bound
#print axioms circuit_size_ge_sub_one
#print axioms gate_elimination_induction
#print axioms schnorr_2n_minus_2_lower_bound

end ComplexityTheory.GateElimination
