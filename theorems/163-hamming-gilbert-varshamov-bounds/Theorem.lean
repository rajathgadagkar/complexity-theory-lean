/-!
# Theorem 163: Hamming Sphere-Packing & Gilbert–Varshamov Coding Bounds

Richard Hamming (1950) proved the fundamental upper bound (sphere-packing bound) on the
size of any binary error-correcting code of block length `n` and minimum distance `d ≥ 2t + 1`:
`|C| · Vol(n, t) ≤ 2^n`. Edgar Gilbert (1952) and Rom Varshamov (1957) proved the matching
existential lower bound: there exists a binary code `C ⊆ {0, 1}^n` of minimum distance `≥ d`
satisfying `|C| · Vol(n, d - 1) ≥ 2^n`.

We formalize both bounds constructively in pure Lean 4:
1. `hamming_sphere_packing_bound`: For any duplicate-free code `C` of words of length `n`
   with pairwise Hamming distance `≥ 2t + 1`, `C.length * ballSize n t ≤ 2 ^ n`.
2. `gilbert_varshamov_bound`: For every `n` and `d ≥ 1`, there exists a duplicate-free
   binary code `C` of words of length `n` with pairwise Hamming distance `≥ d` such that
   `2 ^ n ≤ C.length * ballSize n (d - 1)`.
-/

namespace ComplexityTheory.HammingGilbertVarshamov

/-- Hamming distance between two bitstrings (equal-length lists of `Bool`). -/
def hdist : List Bool → List Bool → Nat
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => (if a ≠ b then 1 else 0) + hdist as bs

theorem hdist_self : ∀ x : List Bool, hdist x x = 0
  | [] => rfl
  | _ :: xs => by simp [hdist, hdist_self xs]

theorem hdist_comm : ∀ x y : List Bool, hdist x y = hdist y x
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    simp only [hdist, hdist_comm as bs]
    cases a <;> cases b <;> rfl

theorem hdist_triangle : ∀ x y z : List Bool,
    x.length = y.length → y.length = z.length →
    hdist x z ≤ hdist x y + hdist y z
  | [], [], [], _, _ => Nat.le_refl 0
  | a :: as, b :: bs, c :: cs, hxy, hyz => by
    simp only [hdist]
    have ih := hdist_triangle as bs cs (Nat.succ.inj hxy) (Nat.succ.inj hyz)
    cases a <;> cases b <;> cases c <;> simp <;> omega

/-- All `2^n` binary strings of length `n`. -/
def allBits : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBits n).map (false :: ·) ++ (allBits n).map (true :: ·)

theorem allBits_length : ∀ n, (allBits n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    simp only [allBits, List.length_append, List.length_map, allBits_length n, Nat.pow_succ]
    omega

theorem allBits_mem_iff : ∀ {n : Nat} {x : List Bool}, x ∈ allBits n ↔ x.length = n
  | 0, [] => by simp [allBits]
  | 0, _ :: _ => by simp [allBits]
  | n + 1, [] => by simp [allBits]
  | n + 1, b :: bs => by
    simp only [allBits, List.mem_append, List.mem_map, List.length_cons]
    cases b with
    | false =>
      constructor
      · rintro (⟨y, hy, heq⟩ | ⟨y, _, heq⟩)
        · cases heq; exact congrArg (· + 1) (allBits_mem_iff.mp hy)
        · cases heq
      · intro hlen
        exact Or.inl ⟨bs, allBits_mem_iff.mpr (Nat.succ.inj hlen), rfl⟩
    | true =>
      constructor
      · rintro (⟨y, _, heq⟩ | ⟨y, hy, heq⟩)
        · cases heq
        · cases heq; exact congrArg (· + 1) (allBits_mem_iff.mp hy)
      · intro hlen
        exact Or.inr ⟨bs, allBits_mem_iff.mpr (Nat.succ.inj hlen), rfl⟩

theorem allBits_nodup : ∀ n, (allBits n).Nodup
  | 0 => by simp [allBits]
  | n + 1 => by
    simp only [allBits]
    rw [List.nodup_append]
    have ih := allBits_nodup n
    have hmap : ∀ (b : Bool) {L : List (List Bool)}, L.Nodup → (L.map (b :: ·)).Nodup := by
      intro b L hL
      induction L with
      | nil => exact List.nodup_nil
      | cons a as iha =>
        simp only [List.map_cons, List.nodup_cons] at hL ⊢
        refine ⟨?_, iha hL.2⟩
        intro hm
        rw [List.mem_map] at hm
        obtain ⟨y, hy, hyeq⟩ := hm
        exact hL.1 ((List.cons.inj hyeq).2 ▸ hy)
    refine ⟨hmap false ih, hmap true ih, ?_⟩
    intro a ha b hb heq
    rw [List.mem_map] at ha hb
    obtain ⟨_, _, rfl⟩ := ha
    obtain ⟨_, _, rfl⟩ := hb
    cases heq

/-- Hamming ball of radius `r` around center `c` inside `{0, 1}^n`. -/
def hammingBall (n r : Nat) (c : List Bool) : List (List Bool) :=
  (allBits n).filter (fun x => decide (hdist c x ≤ r))

/-- Volume `Vol(n, r)` of a Hamming ball of radius `r` around the all-zero word `0^n`. -/
def ballVol (n r : Nat) : Nat :=
  (hammingBall n r (List.replicate n false)).length

/-- Bitwise XOR of two bitstrings. -/
def bitXor : List Bool → List Bool → List Bool
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => xor a b :: bitXor as bs

theorem bitXor_length : ∀ x y : List Bool, x.length = y.length → (bitXor x y).length = x.length
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => by simp [bitXor, bitXor_length xs ys (Nat.succ.inj h)]

theorem bitXor_involutive : ∀ c x : List Bool, c.length = x.length → bitXor c (bitXor c x) = x
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [bitXor, bitXor_involutive as bs (Nat.succ.inj h)]
    cases a <;> cases b <;> rfl

theorem hdist_zero_bitXor : ∀ c x : List Bool, c.length = x.length →
    hdist (List.replicate c.length false) (bitXor c x) = hdist c x
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [List.length_cons, List.replicate_succ, bitXor, hdist,
               hdist_zero_bitXor as bs (Nat.succ.inj h)]
    cases a <;> cases b <;> rfl

/-- Generic duplicate-free list subset cardinality bound. -/
def eraseList {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | x :: xs => if x = a then xs else x :: eraseList a xs

theorem length_eraseList_of_mem {α : Type} [DecidableEq α] (a : α) :
    ∀ {L : List α}, a ∈ L → (eraseList a L).length + 1 = L.length
  | [], h => nomatch h
  | x :: xs, h => by
    simp only [eraseList]
    by_cases hx : x = a
    · simp [hx]
    · simp only [hx, ↓reduceIte, List.length_cons]
      have hm : a ∈ xs := by cases h with | head => exact absurd rfl hx | tail _ h' => exact h'
      have ih := length_eraseList_of_mem a hm; omega

theorem mem_eraseList_of_ne {α : Type} [DecidableEq α] {a b : α} (hne : b ≠ a) :
    ∀ {L : List α}, b ∈ L → b ∈ eraseList a L
  | [], h => nomatch h
  | x :: xs, h => by
    simp only [eraseList]
    by_cases hx : x = a
    · simp only [hx, ↓reduceIte]
      cases h with | head => exact absurd hx hne | tail _ h' => exact h'
    · simp only [hx, ↓reduceIte]
      cases h with | head => exact List.mem_cons_self | tail _ h' => exact List.mem_cons_of_mem x (mem_eraseList_of_ne hne h')

theorem nodup_length_le {α : Type} [DecidableEq α] :
    ∀ {A B : List α}, A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, B, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ B := hsub a List.mem_cons_self
    have hsub' : ∀ x ∈ as, x ∈ eraseList a B := fun x hx =>
      mem_eraseList_of_ne (a := a) (b := x) (fun heq => hnd.1 (heq ▸ hx)) (hsub x (List.mem_cons_of_mem a hx))
    have ih := nodup_length_le hnd.2 hsub'
    have her := length_eraseList_of_mem a ha
    simp only [List.length_cons]
    omega

/-- Translation invariance: every Hamming ball of radius `r` in `{0, 1}^n` has
    exact cardinality `ballVol n r`. -/
theorem hammingBall_length (n r : Nat) (c : List Bool) (hc : c.length = n) :
    (hammingBall n r c).length = ballVol n r := by
  have hmap_le : ∀ (c₁ c₂ : List Bool), c₁.length = n → c₂.length = n →
      (hammingBall n r c₁).length ≤ (hammingBall n r c₂).length := by
    intro c₁ c₂ hc₁ hc₂
    let shift := bitXor c₁ c₂
    have hshift_len : shift.length = n := by
      simp [shift]; rw [bitXor_length c₁ c₂ (by omega), hc₁]
    let mapped := (hammingBall n r c₁).map (bitXor shift)
    have hnd1 : (hammingBall n r c₁).Nodup := (allBits_nodup n).filter _
    have hnd_map : mapped.Nodup := by
      have haux : ∀ {L : List (List Bool)}, L.Nodup → (∀ x ∈ L, x.length = n) →
          (L.map (bitXor shift)).Nodup := by
        intro L hL hlen
        induction L with
        | nil => exact List.nodup_nil
        | cons a as ih =>
          simp only [List.map_cons, List.nodup_cons] at hL ⊢
          refine ⟨?_, ih hL.2 (fun y hy => hlen y (List.mem_cons_of_mem a hy))⟩
          intro hm
          rw [List.mem_map] at hm
          obtain ⟨b, hb, hbeq⟩ := hm
          have ha_len : a.length = n := hlen a List.mem_cons_self
          have hb_len : b.length = n := hlen b (List.mem_cons_of_mem a hb)
          have hinv := congrArg (bitXor shift) hbeq
          rw [bitXor_involutive shift b (by omega), bitXor_involutive shift a (by omega)] at hinv
          exact hL.1 (hinv ▸ hb)
      exact haux hnd1 (fun x hx => allBits_mem_iff.mp (List.mem_filter.mp hx).1)
    have hsub : ∀ y ∈ mapped, y ∈ hammingBall n r c₂ := by
      intro y hy
      rw [List.mem_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have hx_mem := List.mem_filter.mp hx
      have hx_len : x.length = n := allBits_mem_iff.mp hx_mem.1
      have hdist_le : hdist c₁ x ≤ r := of_decide_eq_true hx_mem.2
      rw [hammingBall, List.mem_filter]
      refine ⟨allBits_mem_iff.mpr (by rw [bitXor_length shift x (by omega), hshift_len]), ?_⟩
      apply decide_eq_true
      -- Prove `hdist c₂ (bitXor (bitXor c₁ c₂) x) = hdist c₁ x`
      have hdist_eq : ∀ u v w : List Bool, u.length = v.length → v.length = w.length →
          hdist v (bitXor (bitXor u v) w) = hdist u w := by
        intro u; induction u with
        | nil =>
          intro v w huv hvw
          cases v; cases w; rfl; simp at hvw; simp at huv
        | cons a as iha =>
          intro v w huv hvw
          cases v with
          | nil => simp at huv
          | cons b bs =>
            cases w with
            | nil => simp at hvw
            | cons d ds =>
              simp only [bitXor, hdist, iha bs ds (Nat.succ.inj huv) (Nat.succ.inj hvw)]
              cases a <;> cases b <;> cases d <;> rfl
      rw [hdist_eq c₁ c₂ x (by omega) (by omega)]
      exact hdist_le
    have hle := nodup_length_le hnd_map hsub
    simpa [mapped, List.length_map] using hle
  exact Nat.le_antisymm
    (hmap_le c (List.replicate n false) hc (List.length_replicate))
    (hmap_le (List.replicate n false) c (List.length_replicate) hc)

/-! ### Part 1: Hamming Sphere-Packing Upper Bound -/

/-- **Hamming Sphere-Packing Bound (1950)**:
    If `C` is a duplicate-free binary code of block length `n` and minimum distance `≥ 2t + 1`,
    then `C.length * ballVol n t ≤ 2 ^ n`. -/
theorem hamming_sphere_packing_bound (n t : Nat) (C : List (List Bool))
    (hNodup : C.Nodup)
    (hLen : ∀ c ∈ C, c.length = n)
    (hDist : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → 2 * t + 1 ≤ hdist c₁ c₂) :
    C.length * ballVol n t ≤ 2 ^ n := by
  let unionBalls : List (List Bool) := C.flatMap (hammingBall n t)
  have hunion_len : unionBalls.length = C.length * ballVol n t := by
    have haux : ∀ (L : List (List Bool)), (∀ c ∈ L, c.length = n) →
        (L.flatMap (hammingBall n t)).length = L.length * ballVol n t := by
      intro L hL
      induction L with
      | nil => simp
      | cons c cs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        rw [hammingBall_length n t c (hL c List.mem_cons_self),
            ih (fun c' hc' => hL c' (List.mem_cons_of_mem c hc'))]
        omega
    exact haux C hLen
  have hunion_nodup : unionBalls.Nodup := by
    have haux : ∀ (L : List (List Bool)), L.Nodup → (∀ c ∈ L, c.length = n) →
        (∀ c₁ ∈ L, ∀ c₂ ∈ L, c₁ ≠ c₂ → 2 * t + 1 ≤ hdist c₁ c₂) →
        (L.flatMap (hammingBall n t)).Nodup := by
      intro L hnd hL hD
      induction L with
      | nil => exact List.nodup_nil
      | cons c cs ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.flatMap_cons]
        rw [List.nodup_append]
        refine ⟨(allBits_nodup n).filter _,
                ih hnd.2 (fun x hx => hL x (List.mem_cons_of_mem c hx))
                   (fun x hx y hy hne => hD x (List.mem_cons_of_mem c hx) y (List.mem_cons_of_mem c hy) hne),
                ?_⟩
        intro a ha b hb heq
        subst heq
        rw [List.mem_flatMap] at hb
        obtain ⟨c₂, hc₂, ha₂⟩ := hb
        have hne : c ≠ c₂ := fun h => hnd.1 (h ▸ hc₂)
        have hd_cc2 : 2 * t + 1 ≤ hdist c c₂ := hD c List.mem_cons_self c₂ (List.mem_cons_of_mem c hc₂) hne
        have ha1_d : hdist c a ≤ t := of_decide_eq_true (List.mem_filter.mp ha).2
        have ha2_d : hdist c₂ a ≤ t := of_decide_eq_true (List.mem_filter.mp ha₂).2
        have ha_len : a.length = n := allBits_mem_iff.mp (List.mem_filter.mp ha).1
        have htri := hdist_triangle c a c₂
          (by rw [hL c List.mem_cons_self, ha_len])
          (by rw [ha_len, hL c₂ (List.mem_cons_of_mem c hc₂)])
        rw [hdist_comm a c₂] at htri
        omega
    exact haux C hNodup hLen hDist
  have hunion_sub : ∀ x ∈ unionBalls, x ∈ allBits n := by
    intro x hx
    rw [List.mem_flatMap] at hx
    obtain ⟨_, _, hx'⟩ := hx
    exact (List.mem_filter.mp hx').1
  have hle := nodup_length_le hunion_nodup hunion_sub
  rw [hunion_len, allBits_length] at hle
  exact hle

/-! ### Part 2: Gilbert–Varshamov Greedy Covering Lower Bound -/

/-- Greedily construct a maximal code of minimum distance `≥ d` from a candidate list. -/
def greedyCode (d : Nat) : List (List Bool) → List (List Bool) → List (List Bool)
  | [], acc => acc
  | x :: xs, acc =>
    if acc.all (fun c => decide (d ≤ hdist c x)) then
      greedyCode d xs (x :: acc)
    else
      greedyCode d xs acc

theorem greedyCode_props (n d : Nat) (hd : 1 ≤ d) :
    ∀ (cand acc : List (List Bool)),
      acc.Nodup →
      (∀ c ∈ acc, c.length = n) →
      (∀ c₁ ∈ acc, ∀ c₂ ∈ acc, c₁ ≠ c₂ → d ≤ hdist c₁ c₂) →
      (∀ x ∈ cand, x.length = n) →
      let C := greedyCode d cand acc
      C.Nodup ∧
      (∀ c ∈ C, c.length = n) ∧
      (∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → d ≤ hdist c₁ c₂) ∧
      (∀ c ∈ acc, c ∈ C) ∧
      (∀ x ∈ cand, ∃ c ∈ C, hdist c x ≤ d - 1)
  | [], acc, hnd, hlen, hdist_acc, _ =>
    ⟨hnd, hlen, hdist_acc, fun _ h => h, fun _ h => nomatch h⟩
  | x :: xs, acc, hnd, hlen, hdist_acc, hcand_len => by
    have hx_len : x.length = n := hcand_len x List.mem_cons_self
    have hxs_len : ∀ y ∈ xs, y.length = n := fun y hy => hcand_len y (List.mem_cons_of_mem x hy)
    simp only [greedyCode]
    split
    · next hall =>
      have hfar : ∀ c ∈ acc, d ≤ hdist c x := fun c hc =>
        of_decide_eq_true (List.all_eq_true.mp hall c hc)
      have hx_not_mem : x ∉ acc := by
        intro hm
        have := hfar x hm
        rw [hdist_self] at this
        omega
      have hnd' : (x :: acc).Nodup := List.nodup_cons.mpr ⟨hx_not_mem, hnd⟩
      have hlen' : ∀ c ∈ x :: acc, c.length = n := by
        intro c hc
        cases hc with
        | head => exact hx_len
        | tail _ hc' => exact hlen c hc'
      have hdist' : ∀ c₁ ∈ x :: acc, ∀ c₂ ∈ x :: acc, c₁ ≠ c₂ → d ≤ hdist c₁ c₂ := by
        intro c₁ hc₁ c₂ hc₂ hne
        cases hc₁ with
        | head =>
          cases hc₂ with
          | head => exact absurd rfl hne
          | tail _ hc₂' => rw [hdist_comm]; exact hfar c₂ hc₂'
        | tail _ hc₁' =>
          cases hc₂ with
          | head => exact hfar c₁ hc₁'
          | tail _ hc₂' => exact hdist_acc c₁ hc₁' c₂ hc₂' hne
      obtain ⟨r1, r2, r3, r4, r5⟩ := greedyCode_props n d hd xs (x :: acc) hnd' hlen' hdist' hxs_len
      refine ⟨r1, r2, r3, fun c hc => r4 c (List.mem_cons_of_mem x hc), fun y hy => ?_⟩
      cases hy with
      | head =>
        exact ⟨x, r4 x List.mem_cons_self, by rw [hdist_self]; omega⟩
      | tail _ hy' => exact r5 y hy'
    · next hnotall =>
      -- Some `c ∈ acc` has `hdist c x < d`, i.e., `hdist c x ≤ d - 1`
      have hex : ∃ c ∈ acc, hdist c x ≤ d - 1 := by
        apply Classical.byContradiction
        intro hnone
        apply hnotall
        rw [List.all_eq_true]
        intro c hc
        apply decide_eq_true
        apply Classical.byContradiction
        intro hlt
        exact hnone ⟨c, hc, by omega⟩
      obtain ⟨r1, r2, r3, r4, r5⟩ := greedyCode_props n d hd xs acc hnd hlen hdist_acc hxs_len
      refine ⟨r1, r2, r3, r4, fun y hy => ?_⟩
      cases hy with
      | head =>
        obtain ⟨c, hc, hcd⟩ := hex
        exact ⟨c, r4 c hc, hcd⟩
      | tail _ hy' => exact r5 y hy'

/-- **Gilbert–Varshamov Lower Bound (1952 / 1957)**:
    For every block length `n` and minimum distance `d ≥ 1`, there exists a duplicate-free
    binary code `C ⊆ {0, 1}^n` of minimum distance `≥ d` satisfying
    `2 ^ n ≤ C.length * ballVol n (d - 1)`. -/
theorem gilbert_varshamov_bound (n d : Nat) (hd : 1 ≤ d) :
    ∃ C : List (List Bool),
      C.Nodup ∧
      (∀ c ∈ C, c.length = n) ∧
      (∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → d ≤ hdist c₁ c₂) ∧
      2 ^ n ≤ C.length * ballVol n (d - 1) := by
  let C := greedyCode d (allBits n) []
  obtain ⟨hnd, hlen, hdist_C, _, hcover⟩ :=
    greedyCode_props n d hd (allBits n) [] List.nodup_nil
      (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ hx => allBits_mem_iff.mp hx)
  refine ⟨C, hnd, hlen, hdist_C, ?_⟩
  let unionBalls := C.flatMap (hammingBall n (d - 1))
  have hunion_len : unionBalls.length = C.length * ballVol n (d - 1) := by
    have haux : ∀ (L : List (List Bool)), (∀ c ∈ L, c.length = n) →
        (L.flatMap (hammingBall n (d - 1))).length = L.length * ballVol n (d - 1) := by
      intro L hL
      induction L with
      | nil => simp
      | cons c cs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        rw [hammingBall_length n (d - 1) c (hL c List.mem_cons_self),
            ih (fun c' hc' => hL c' (List.mem_cons_of_mem c hc'))]
        omega
    exact haux C hlen
  have hsub : ∀ x ∈ allBits n, x ∈ unionBalls := by
    intro x hx
    obtain ⟨c, hc, hcd⟩ := hcover x hx
    rw [List.mem_flatMap]
    exact ⟨c, hc, List.mem_filter.mpr ⟨hx, decide_eq_true hcd⟩⟩
  have hle := nodup_length_le (allBits_nodup n) hsub
  rw [allBits_length, hunion_len] at hle
  exact hle

#print axioms hamming_sphere_packing_bound
#print axioms gilbert_varshamov_bound

end ComplexityTheory.HammingGilbertVarshamov
