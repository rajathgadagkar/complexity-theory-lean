/-!
# Theorem 6: Deterministic Communication Complexity — Rectangles, Fooling Sets, and EQ_n

This file formalizes Yao's (1979) deterministic two-party communication complexity
framework and the Fooling Set Lower Bound Method:
1. Deterministic communication protocols as binary decision trees (`Protocol X Y`),
   evaluation (`Protocol.eval`), depth (`Protocol.depth`), leaves (`Protocol.leaves`),
   and transcript paths (`Protocol.transcript`).
2. Tree bound (`leaves_le_two_pow_depth`): `P.leaves ≤ 2 ^ P.depth`.
3. Combinatorial Rectangle Property (`transcript_rectangle`):
   every protocol transcript induces a combinatorial rectangle `A × B ⊆ X × Y`.
4. Monochromaticity (`transcript_monochromatic`):
   inputs sharing a transcript produce the same output.
5. Fooling Set Lower Bound (`fooling_set_leaves_bound`, `fooling_set_depth_bound`):
   if `f` has a fooling set of size `k`, then every deterministic protocol computing `f`
   has at least `k` leaves and satisfies `k ≤ 2 ^ P.depth`.
6. Tight Lower Bound for Equality (`eq_comm_lower_bound`):
   every deterministic protocol computing `EQ_n` on `n`-bit strings requires depth `≥ n`.

Zero external dependencies; verified in pure Lean 4.
-/

namespace ComplexityTheory.CommunicationComplexity

/-- A deterministic two-party communication protocol between Alice (holding `x : X`)
    and Bob (holding `y : Y`) producing a Boolean output. -/
inductive Protocol (X Y : Type) where
  | leaf (out : Bool) : Protocol X Y
  | alice (bit : X → Bool) (onFalse onTrue : Protocol X Y) : Protocol X Y
  | bob (bit : Y → Bool) (onFalse onTrue : Protocol X Y) : Protocol X Y

/-- Output of protocol `P` on input `(x, y)`. -/
def Protocol.eval {X Y : Type} : Protocol X Y → X → Y → Bool
  | .leaf out, _, _ => out
  | .alice bit l r, x, y => if bit x then r.eval x y else l.eval x y
  | .bob bit l r, x, y => if bit y then r.eval x y else l.eval x y

/-- Worst-case communication cost (depth of the protocol tree). -/
def Protocol.depth {X Y : Type} : Protocol X Y → Nat
  | .leaf _ => 0
  | .alice _ l r => 1 + max l.depth r.depth
  | .bob _ l r => 1 + max l.depth r.depth

/-- Number of leaves in the protocol tree. -/
def Protocol.leaves {X Y : Type} : Protocol X Y → Nat
  | .leaf _ => 1
  | .alice _ l r => l.leaves + r.leaves
  | .bob _ l r => l.leaves + r.leaves

/-- Root-to-leaf transcript (sequence of bits communicated) on input `(x, y)`. -/
def Protocol.transcript {X Y : Type} : Protocol X Y → X → Y → List Bool
  | .leaf _, _, _ => []
  | .alice bit l r, x, y =>
    if bit x then true :: r.transcript x y else false :: l.transcript x y
  | .bob bit l r, x, y =>
    if bit y then true :: r.transcript x y else false :: l.transcript x y

/-- List of all root-to-leaf transcripts of protocol `P`. -/
def Protocol.allTranscripts {X Y : Type} : Protocol X Y → List (List Bool)
  | .leaf _ => [[]]
  | .alice _ l r => (l.allTranscripts.map (false :: ·)) ++ (r.allTranscripts.map (true :: ·))
  | .bob _ l r => (l.allTranscripts.map (false :: ·)) ++ (r.allTranscripts.map (true :: ·))

/-- Every leaf count is bounded by `2 ^ depth`. -/
theorem Protocol.leaves_le_two_pow_depth {X Y : Type} (P : Protocol X Y) :
    P.leaves ≤ 2 ^ P.depth := by
  induction P with
  | leaf _ =>
    simp [Protocol.leaves, Protocol.depth]
  | alice _ l r ihl ihr =>
    simp only [Protocol.leaves, Protocol.depth]
    have h1 : 2 ^ l.depth ≤ 2 ^ max l.depth r.depth :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
    have h2 : 2 ^ r.depth ≤ 2 ^ max l.depth r.depth :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
    have hpow : 2 ^ (1 + max l.depth r.depth) = 2 ^ max l.depth r.depth + 2 ^ max l.depth r.depth := by
      rw [Nat.add_comm, Nat.pow_succ]
      omega
    omega
  | bob _ l r ihl ihr =>
    simp only [Protocol.leaves, Protocol.depth]
    have h1 : 2 ^ l.depth ≤ 2 ^ max l.depth r.depth :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
    have h2 : 2 ^ r.depth ≤ 2 ^ max l.depth r.depth :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
    have hpow : 2 ^ (1 + max l.depth r.depth) = 2 ^ max l.depth r.depth + 2 ^ max l.depth r.depth := by
      rw [Nat.add_comm, Nat.pow_succ]
      omega
    omega

/-- The number of transcripts in `allTranscripts` equals `P.leaves`. -/
theorem Protocol.length_allTranscripts {X Y : Type} (P : Protocol X Y) :
    P.allTranscripts.length = P.leaves := by
  induction P with
  | leaf _ => rfl
  | alice _ l r ihl ihr =>
    simp [Protocol.allTranscripts, Protocol.leaves, ihl, ihr]
  | bob _ l r ihl ihr =>
    simp [Protocol.allTranscripts, Protocol.leaves, ihl, ihr]

/-- Every realized transcript belongs to `allTranscripts`. -/
theorem Protocol.transcript_mem_allTranscripts {X Y : Type} (P : Protocol X Y) (x : X) (y : Y) :
    P.transcript x y ∈ P.allTranscripts := by
  induction P with
  | leaf _ =>
    simp [Protocol.transcript, Protocol.allTranscripts]
  | alice bit l r ihl ihr =>
    simp only [Protocol.transcript, Protocol.allTranscripts, List.mem_append, List.mem_map]
    cases bit x with
    | false =>
      left
      exact ⟨l.transcript x y, ihl, rfl⟩
    | true =>
      right
      exact ⟨r.transcript x y, ihr, rfl⟩
  | bob bit l r ihl ihr =>
    simp only [Protocol.transcript, Protocol.allTranscripts, List.mem_append, List.mem_map]
    cases bit y with
    | false =>
      left
      exact ⟨l.transcript x y, ihl, rfl⟩
    | true =>
      right
      exact ⟨r.transcript x y, ihr, rfl⟩

/-- Combinatorial Rectangle Property:
    if `(x₁, y₁)` and `(x₂, y₂)` produce the same transcript, then `(x₁, y₂)` and `(x₂, y₁)`
    also produce that exact same transcript. -/
theorem Protocol.transcript_rectangle {X Y : Type} (P : Protocol X Y)
    {x₁ x₂ : X} {y₁ y₂ : Y}
    (h : P.transcript x₁ y₁ = P.transcript x₂ y₂) :
    P.transcript x₁ y₂ = P.transcript x₁ y₁ ∧ P.transcript x₂ y₁ = P.transcript x₁ y₁ := by
  induction P with
  | leaf _ =>
    exact ⟨rfl, rfl⟩
  | alice bit l r ihl ihr =>
    simp only [Protocol.transcript] at h ⊢
    cases h1 : bit x₁ <;> cases h2 : bit x₂ <;> simp [h1, h2] at h ⊢
    · exact ihl h
    · exact ihr h
  | bob bit l r ihl ihr =>
    simp only [Protocol.transcript] at h ⊢
    cases h1 : bit y₁ <;> cases h2 : bit y₂ <;> simp [h1, h2] at h ⊢
    · exact ihl h
    · exact ihr h

/-- Monochromaticity of Leaves:
    inputs reaching the same leaf produce the same output. -/
theorem Protocol.transcript_monochromatic {X Y : Type} (P : Protocol X Y)
    {x₁ x₂ : X} {y₁ y₂ : Y}
    (h : P.transcript x₁ y₁ = P.transcript x₂ y₂) :
    P.eval x₁ y₁ = P.eval x₂ y₂ := by
  induction P with
  | leaf _ => rfl
  | alice bit l r ihl ihr =>
    simp only [Protocol.transcript] at h
    simp only [Protocol.eval]
    cases h1 : bit x₁ <;> cases h2 : bit x₂ <;> simp [h1, h2] at h ⊢
    · exact ihl h
    · exact ihr h
  | bob bit l r ihl ihr =>
    simp only [Protocol.transcript] at h
    simp only [Protocol.eval]
    cases h1 : bit y₁ <;> cases h2 : bit y₂ <;> simp [h1, h2] at h ⊢
    · exact ihl h
    · exact ihr h

/-! ### Fooling Sets and Lower Bounds -/

/-- A protocol `P` computes `f : X → Y → Bool` if `P.eval x y = f x y` for all `x, y`. -/
def Computes {X Y : Type} (P : Protocol X Y) (f : X → Y → Bool) : Prop :=
  ∀ x y, P.eval x y = f x y

/-- A list `S : List (X × Y)` is a `b`-fooling set for `f` if:
    1. `S` has no duplicates (`S.Nodup`);
    2. `f x y = b` for every `(x, y) ∈ S`;
    3. for every pair of distinct elements `(x₁, y₁), (x₂, y₂) ∈ S`,
       at least one of `f x₁ y₂ ≠ b` or `f x₂ y₁ ≠ b` holds. -/
structure IsFoolingSet {X Y : Type} (f : X → Y → Bool) (S : List (X × Y)) (b : Bool) : Prop where
  nodup : S.Nodup
  all_eq : ∀ p ∈ S, f p.1 p.2 = b
  fool : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → f p.1 q.2 ≠ b ∨ f q.1 p.2 ≠ b

/-- Key Lemma: in any protocol computing `f`, distinct elements of a fooling set
    must follow distinct transcripts (i.e., land in distinct monochromatic rectangles). -/
theorem fooling_set_transcript_inj {X Y : Type} {f : X → Y → Bool} {S : List (X × Y)} {b : Bool}
    (hfool : IsFoolingSet f S b) {P : Protocol X Y} (hcomp : Computes P f)
    {p q : X × Y} (hp : p ∈ S) (hq : q ∈ S)
    (htr : P.transcript p.1 p.2 = P.transcript q.1 q.2) : p = q := by
  apply Classical.byContradiction
  intro hne
  have ⟨hrect1, hrect2⟩ := P.transcript_rectangle htr
  have hval_p : P.eval p.1 p.2 = b := (hcomp p.1 p.2).trans (hfool.all_eq p hp)
  have hval_pq : f p.1 q.2 = b := by
    rw [← hcomp p.1 q.2, P.transcript_monochromatic hrect1, hval_p]
  have hval_qp : f q.1 p.2 = b := by
    rw [← hcomp q.1 p.2, P.transcript_monochromatic hrect2, hval_p]
  cases hfool.fool p hp q hq hne with
  | inl h => exact h hval_pq
  | inr h => exact h hval_qp

/-- Pigeonhole for `List.Nodup`: if `L₁` has no duplicates and every element of `L₁`
    lies in `L₂`, then `L₁.length ≤ L₂.length`. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {L₁ L₂ : List α}, L₁.Nodup → (∀ x ∈ L₁, x ∈ L₂) → L₁.length ≤ L₂.length := by
  intro L₁
  induction L₁ with
  | nil =>
    intro L₂ _ _
    exact Nat.zero_le _
  | cons a t ih =>
    intro L₂ hnodup hsub
    have hnotmem : a ∉ t := (List.nodup_cons.mp hnodup).1
    have htnodup : t.Nodup := (List.nodup_cons.mp hnodup).2
    have ha_in : a ∈ L₂ := hsub a (List.mem_cons_self ..)
    have htsub : ∀ x ∈ t, x ∈ L₂.erase a := by
      intro x hxt
      have hne : x ≠ a := fun heq => hnotmem (heq ▸ hxt)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hxt))
    have hrec : t.length ≤ (L₂.erase a).length := ih htnodup htsub
    have herase : (L₂.erase a).length + 1 = L₂.length := by
      rw [List.length_erase_of_mem ha_in]
      have hpos : 0 < L₂.length := List.length_pos_of_mem ha_in
      omega
    simp only [List.length_cons]
    omega

/-- Helper: mapping an injective function over a `Nodup` list preserves `Nodup`. -/
theorem nodup_map_on {α β : Type} {f : α → β} {L : List α}
    (hnodup : L.Nodup) (hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) :
    (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have ⟨ha, ht⟩ := List.nodup_cons.mp hnodup
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro hmem
      obtain ⟨b, hbt, hfb⟩ := List.mem_map.mp hmem
      have heq : b = a := hinj b (List.mem_cons_of_mem a hbt) a (List.mem_cons_self ..) hfb
      exact ha (heq ▸ hbt)
    · exact ih ht (fun x hx y hy =>
        hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))

/-- Fooling Set Leaf Lower Bound:
    every deterministic protocol computing `f` has at least `|S|` leaves. -/
theorem fooling_set_leaves_bound {X Y : Type} {f : X → Y → Bool} {S : List (X × Y)} {b : Bool}
    (hfool : IsFoolingSet f S b) {P : Protocol X Y} (hcomp : Computes P f) :
    S.length ≤ P.leaves := by
  let trs := S.map (fun p => P.transcript p.1 p.2)
  have hnodup : trs.Nodup := nodup_map_on hfool.nodup (fun p hp q hq htr =>
    fooling_set_transcript_inj hfool hcomp hp hq htr)
  have hsub : ∀ t ∈ trs, t ∈ P.allTranscripts := by
    intro t ht
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht
    exact P.transcript_mem_allTranscripts p.1 p.2
  have hle := nodup_length_le_of_subset hnodup hsub
  rw [List.length_map, P.length_allTranscripts] at hle
  exact hle

/-- Fooling Set Depth Lower Bound:
    `|S| ≤ 2 ^ P.depth` for every deterministic protocol computing `f`. -/
theorem fooling_set_depth_bound {X Y : Type} {f : X → Y → Bool} {S : List (X × Y)} {b : Bool}
    (hfool : IsFoolingSet f S b) {P : Protocol X Y} (hcomp : Computes P f) :
    S.length ≤ 2 ^ P.depth :=
  Nat.le_trans (fooling_set_leaves_bound hfool hcomp) P.leaves_le_two_pow_depth

/-! ### Application: Tight Lower Bound `D(EQ_n) ≥ n` -/

/-- The Equality function on `n`-bit inputs (represented as `Fin (2^n)`). -/
def EQ (n : Nat) (x y : Fin (2 ^ n)) : Bool :=
  decide (x = y)

/-- The diagonal list `[(0, 0), (1, 1), ..., (2^n - 1, 2^n - 1)]`. -/
def diagList (m : Nat) : List (Fin m × Fin m) :=
  (List.finRange m).map (fun x => (x, x))

theorem diagList_nodup (m : Nat) : (diagList m).Nodup := by
  apply nodup_map_on (List.nodup_finRange m)
  intro x _ y _ heq
  exact congrArg Prod.fst heq

theorem diagList_isFoolingSet (n : Nat) :
    IsFoolingSet (EQ n) (diagList (2 ^ n)) true where
  nodup := diagList_nodup (2 ^ n)
  all_eq := by
    intro p hp
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
    simp [EQ]
  fool := by
    intro p hp q hq hne
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hq
    left
    have hxy : x ≠ y := fun heq => hne (by rw [heq])
    simp [EQ, hxy]

/-- Main Application: Every deterministic communication protocol computing `EQ_n`
    must communicate at least `n` bits (`n ≤ P.depth`). -/
theorem eq_comm_lower_bound (n : Nat) (P : Protocol (Fin (2 ^ n)) (Fin (2 ^ n)))
    (hcomp : Computes P (EQ n)) :
    n ≤ P.depth := by
  have hbound := fooling_set_depth_bound (diagList_isFoolingSet n) hcomp
  have hlen : (diagList (2 ^ n)).length = 2 ^ n := by
    simp [diagList, List.length_finRange]
  rw [hlen] at hbound
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hbound

#print axioms Protocol.leaves_le_two_pow_depth
#print axioms Protocol.transcript_rectangle
#print axioms Protocol.transcript_monochromatic
#print axioms fooling_set_leaves_bound
#print axioms fooling_set_depth_bound
#print axioms eq_comm_lower_bound

end ComplexityTheory.CommunicationComplexity
