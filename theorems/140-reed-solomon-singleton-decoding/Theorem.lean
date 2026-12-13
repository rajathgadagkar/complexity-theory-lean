/-
  Theorem 140: Reed–Solomon Codes, Singleton Bound & Unique Decoding (1960 / 1964)
  ================================================================================
  Zero-dependency pure Lean 4 formalization (`leanprover/lean4:v4.36.0`).

  Formalizes three foundational theorems of algebraic coding theory:
    1. `hammingDist_triangle` & `unique_decoding_radius`:
       Hamming distance satisfies the triangle inequality, so any code of minimum
       distance `d` uniquely decodes up to `t` errors whenever `2 * t < d`.
    2. `singleton_bound` (Singleton 1964):
       Every `q`-ary block code `C ⊆ (Fin n → Fin q)` of minimum distance `d`
       (`1 ≤ d ≤ n`) satisfies `|C| ≤ q ^ (n - d + 1)`.
    3. `reed_solomon_mds` (Reed & Solomon 1960):
       Evaluating degree-`< k` polynomials over a field `F` at `n` distinct points
       produces a linear `[n, k, n - k + 1]` code achieving the Singleton bound
       with equality (Maximum Distance Separable).
-/

namespace ComplexityTheory.ReedSolomonSingleton

/-! ### 1. Hamming Distance & Unique Decoding Radius -/

/-- Hamming distance between two length-`n` words over `Alpha`. -/
def hammingDist {n : Nat} {Alpha : Type} [DecidableEq Alpha] (u v : Fin n → Alpha) : Nat :=
  (List.finRange n).foldl (fun acc i => if u i ≠ v i then acc + 1 else acc) 0

theorem hammingDist_symm {n : Nat} {Alpha : Type} [DecidableEq Alpha] (u v : Fin n → Alpha) :
    hammingDist u v = hammingDist v u := by
  unfold hammingDist
  congr 1; funext acc i
  by_cases h : u i = v i
  · simp [h]
  · simp [h, Ne.symm h]

/-- Hamming distance satisfies the triangle inequality. -/
theorem hammingDist_triangle {n : Nat} {Alpha : Type} [DecidableEq Alpha]
    (u v w : Fin n → Alpha) :
    hammingDist u w ≤ hammingDist u v + hammingDist v w := by
  unfold hammingDist
  have aux : ∀ (l : List (Fin n)) (a b c : Nat), a ≤ b + c →
      l.foldl (fun acc i => if u i ≠ w i then acc + 1 else acc) a ≤
      l.foldl (fun acc i => if u i ≠ v i then acc + 1 else acc) b +
      l.foldl (fun acc i => if v i ≠ w i then acc + 1 else acc) c := by
    intro l
    induction l with
    | nil => intro _ _ _ h; exact h
    | cons i rest ih =>
      intro a b c h
      simp only [List.foldl_cons]
      apply ih
      by_cases huv : u i = v i <;> by_cases hvw : v i = w i <;> by_cases huw : u i = w i <;> simp_all <;> omega
  exact aux (List.finRange n) 0 0 0 (Nat.le_refl 0)

/-- **Unique Decoding Radius Theorem**:
    If `c₁, c₂` are distinct codewords with `hammingDist c₁ c₂ ≥ d` and `2 * t < d`,
    then no received word `r` can lie within Hamming distance `t` of both `c₁` and `c₂`. -/
theorem unique_decoding_radius {n d t : Nat} {Alpha : Type} [DecidableEq Alpha]
    (r c₁ c₂ : Fin n → Alpha)
    (hdist : d ≤ hammingDist c₁ c₂)
    (ht : 2 * t < d)
    (h1 : hammingDist r c₁ ≤ t)
    (h2 : hammingDist r c₂ ≤ t) : False := by
  have htri := hammingDist_triangle c₁ r c₂
  rw [hammingDist_symm c₁ r] at htri
  omega

/-! ### 2. The Singleton Bound (`|C| ≤ q^(n - d + 1)`) -/

/-- Exact enumeration of all `q^m` functions `Fin m → Fin q`. -/
def allWords : (m q : Nat) → List (Fin m → Fin q)
  | 0, _ => [fun i => Fin.elim0 i]
  | m + 1, q =>
    (List.finRange q).flatMap (fun a => (allWords m q).map (fun (w : Fin m → Fin q) => (Fin.cases a w : Fin (m + 1) → Fin q)))

theorem allWords_length (m q : Nat) : (allWords m q).length = q ^ m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [allWords]
    have hflat : ∀ (l : List (Fin q)),
        (l.flatMap (fun a => (allWords k q).map (fun (w : Fin k → Fin q) => (Fin.cases a w : Fin (k + 1) → Fin q)))).length =
        l.length * (allWords k q).length := by
      intro l; induction l with
      | nil => simp
      | cons a rest ihr =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ihr]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hflat, List.length_finRange, ih, Nat.pow_succ, Nat.mul_comm]

theorem mem_allWords (m q : Nat) (w : Fin m → Fin q) : w ∈ allWords m q := by
  induction m with
  | zero =>
    simp only [allWords, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | succ k ih =>
    simp only [allWords, List.mem_flatMap, List.mem_map]
    refine ⟨w 0, List.mem_finRange _, fun i => w i.succ, ih _, ?_⟩
    funext i; refine Fin.cases rfl (fun _ => rfl) i

theorem nodup_length_le_of_subset {Alpha : Type} (l₁ l₂ : List Alpha)
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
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
    simp only [List.length_cons, List.length_append] at this ⊢; omega

/-- **Singleton Bound (1964)**:
    Every `q`-ary block code `C` of blocklength `n` and minimum distance `d`
    (`1 ≤ d ≤ n`) satisfies `|C| ≤ q ^ (n - d + 1)`. -/
theorem singleton_bound {n q d : Nat} (C : List (Fin n → Fin q))
    (hnd : C.Nodup) (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hmin : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → d ≤ hammingDist u v) :
    C.length ≤ q ^ (n - d + 1) := by
  let m := n - d + 1
  have hm_le : m ≤ n := by omega
  let proj : (Fin n → Fin q) → (Fin m → Fin q) :=
    fun w i => w ⟨i.val, by have := i.isLt; omega⟩
  -- `proj` is injective on `C`
  have hinj : ∀ u ∈ C, ∀ v ∈ C, proj u = proj v → u = v := by
    intro u hu v hv hproj
    apply Classical.byContradiction
    intro hne
    have hdist := hmin u hu v hv hne
    -- Since `u` and `v` agree on all `i < m`, they can differ on at most `n - m = d - 1` positions
    have hagree : ∀ i : Fin n, i.val < m → u i = v i := by
      intro i hi
      have h := congrFun hproj ⟨i.val, hi⟩
      simpa [proj] using h
    have hle : hammingDist u v ≤ n - m := by
      unfold hammingDist
      have hbound : ∀ (l : List (Fin n)) (acc : Nat),
          l.foldl (fun a i => if u i ≠ v i then a + 1 else a) acc ≤
          l.foldl (fun a i => if m ≤ i.val then a + 1 else a) acc := by
        intro l
        induction l with
        | nil => intro acc; exact Nat.le_refl acc
        | cons i rest ihr =>
          intro acc; simp only [List.foldl_cons]
          by_cases hlt : i.val < m
          · have hge : ¬ (m ≤ i.val) := by omega
            have heq := hagree i hlt
            simp only [heq, ne_eq, not_true_eq_false, ↓reduceIte, hge]
            exact ihr acc
          · have hge : m ≤ i.val := by omega
            simp only [hge, ↓reduceIte]
            have hmono : ∀ (r : List (Fin n)) (a b : Nat), a ≤ b →
                r.foldl (fun x j => if u j ≠ v j then x + 1 else x) a ≤
                r.foldl (fun x j => if m ≤ j.val then x + 1 else x) b := by
              intro r; induction r with
              | nil => intro _ _ hab; exact hab
              | cons j rs ihs =>
                intro a b hab; simp only [List.foldl_cons]
                by_cases hj : j.val < m
                · have hjg : ¬ (m ≤ j.val) := by omega
                  have hjeq := hagree j hj
                  simp only [hjeq, ne_eq, not_true_eq_false, ↓reduceIte, hjg]
                  exact ihs a b hab
                · have hjg : m ≤ j.val := by omega
                  simp only [hjg, ↓reduceIte]
                  split <;> exact ihs _ _ (by omega)
            split <;> exact hmono rest _ _ (by omega)
      have hcnt : ∀ (r : Nat),
          (List.finRange r).foldl (fun a i => if m ≤ i.val then a + 1 else a) 0 = r - m := by
        intro r
        induction r with
        | zero => simp
        | succ k ihk =>
          rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hmap : ((List.finRange k).map Fin.castSucc).foldl
              (fun a (i : Fin (k + 1)) => if m ≤ i.val then a + 1 else a) 0 =
              (List.finRange k).foldl (fun a (i : Fin k) => if m ≤ i.val then a + 1 else a) 0 := by
            rw [List.foldl_map]; rfl
          rw [hmap, ihk]
          simp only [Fin.val_last]
          by_cases hmk : m ≤ k <;> simp [hmk] <;> omega
      exact Nat.le_trans (hbound (List.finRange n) 0) (by rw [hcnt n]; exact Nat.le_refl _)
    omega
  -- Hence `C.map proj` is `Nodup` and a subset of `allWords m q`
  have hmap_nd : (C.map proj).Nodup := by
    have aux : ∀ (l : List (Fin n → Fin q)), l.Nodup → (∀ u ∈ l, u ∈ C) → (l.map proj).Nodup := by
      intro l; induction l with
      | nil => intro _ _; exact List.nodup_nil
      | cons a t ih =>
        intro hndl hsub; rw [List.nodup_cons] at hndl
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hndl.2 (fun u hu => hsub u (List.mem_cons_of_mem a hu))⟩
        intro hm; rw [List.mem_map] at hm
        obtain ⟨b, hb, hpb⟩ := hm
        have hba := hinj b (hsub b (List.mem_cons_of_mem a hb)) a (hsub a List.mem_cons_self) hpb
        subst hba; exact hndl.1 hb
    exact aux C hnd (fun _ h => h)
  have hle := nodup_length_le_of_subset (C.map proj) (allWords m q) hmap_nd
    (fun w _ => mem_allWords m q w)
  rw [List.length_map, allWords_length] at hle
  exact hle

/-! ### 3. Reed–Solomon Codes Achieve the Singleton Bound (MDS, 1960) -/

/-- Minimal self-contained field structure for Reed–Solomon polynomial evaluation. -/
structure Field (R : Type) where
  zero : R
  one  : R
  add  : R → R → R
  neg  : R → R
  mul  : R → R → R
  inv  : R → R
  add_comm   : ∀ a b, add a b = add b a
  add_assoc  : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add   : ∀ a, add zero a = a
  add_neg    : ∀ a, add a (neg a) = zero
  mul_comm   : ∀ a b, mul a b = mul b a
  mul_assoc  : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul    : ∀ a, mul one a = a
  mul_add    : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv    : ∀ a, a ≠ zero → mul a (inv a) = one

namespace Field
variable {R : Type} (F : Field R)
def sub (a b : R) : R := F.add a (F.neg b)
theorem add_zero (a : R) : F.add a F.zero = a := by rw [F.add_comm, F.zero_add]
theorem add_mul (a b c : R) : F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.mul_add, F.mul_comm c a, F.mul_comm c b]
theorem neg_add (a : R) : F.add (F.neg a) a = F.zero := by rw [F.add_comm, F.add_neg]
theorem add_left_cancel {a b c : R} (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.neg_add, F.zero_add, F.zero_add] at h1; exact h1
theorem mul_zero (a : R) : F.mul a F.zero = F.zero := by
  apply F.add_left_cancel (a := F.mul a F.zero); rw [← F.mul_add, F.zero_add, F.add_zero]
theorem zero_mul (a : R) : F.mul F.zero a = F.zero := by rw [F.mul_comm, F.mul_zero]
theorem neg_mul (a b : R) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  apply F.add_left_cancel (a := F.mul a b); rw [← F.add_mul, F.add_neg, F.zero_mul, F.add_neg]
theorem mul_neg (a b : R) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  rw [F.mul_comm, F.neg_mul, F.mul_comm]
theorem sub_eq_zero_iff {a b : R} : F.sub a b = F.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => F.add x b) h
    unfold sub at h1; rw [F.add_assoc, F.neg_add, F.add_zero, F.zero_add] at h1; exact h1
  · intro h; subst h; exact F.add_neg a
theorem mul_eq_zero {a b : R} (h : F.mul a b = F.zero) : a = F.zero ∨ b = F.zero := by
  by_cases ha : a = F.zero
  · exact Or.inl ha
  · right
    have h1 := congrArg (F.mul (F.inv a)) h
    rw [← F.mul_assoc, F.mul_comm (F.inv a) a, F.mul_inv a ha, F.one_mul, F.mul_zero] at h1
    exact h1
end Field

def evalPoly {R : Type} (F : Field R) : List R → R → R
  | [], _ => F.zero
  | c :: cs, x => F.add c (F.mul x (evalPoly F cs x))

def polySub {R : Type} (F : Field R) : List R → List R → List R
  | [], [] => []
  | [], b :: qs => F.neg b :: polySub F [] qs
  | a :: ps, [] => a :: ps
  | a :: ps, b :: qs => F.sub a b :: polySub F ps qs

theorem polySub_length_le {R : Type} (F : Field R) (p q : List R) :
    (polySub F p q).length ≤ max p.length q.length := by
  induction p generalizing q with
  | nil =>
    induction q with
    | nil => simp [polySub]
    | cons _ _ ihq => simp only [polySub, List.length_cons, List.length_nil] at ihq ⊢; omega
  | cons a ps ih =>
    cases q with
    | nil => simp [polySub]
    | cons b qs => simp only [polySub, List.length_cons]; have := ih qs; omega

theorem evalPoly_polySub {R : Type} (F : Field R) (p q : List R) (x : R) :
    evalPoly F (polySub F p q) x = F.sub (evalPoly F p x) (evalPoly F q x) := by
  have hneg0 : F.neg F.zero = F.zero := by
    apply F.add_left_cancel (a := F.zero); rw [F.add_neg, F.zero_add]
  have hneg_add : ∀ a b : R, F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
    intro a b; apply F.add_left_cancel (a := F.add a b)
    rw [F.add_neg, F.add_assoc, ← F.add_assoc b, F.add_comm b (F.neg a),
        ← F.add_assoc a, ← F.add_assoc a, F.add_neg, F.zero_add, F.add_neg]
  induction p generalizing q with
  | nil =>
    induction q with
    | nil => simp [polySub, evalPoly, Field.sub, hneg0, F.zero_add]
    | cons b qs ihq =>
      simp only [polySub, evalPoly] at ihq ⊢
      rw [ihq]; unfold Field.sub
      rw [F.zero_add, F.zero_add, hneg_add, F.mul_neg]
  | cons a ps ih =>
    cases q with
    | nil => simp [polySub, evalPoly, Field.sub, hneg0, F.add_zero]
    | cons b qs =>
      simp only [polySub, evalPoly, ih qs]
      unfold Field.sub
      rw [hneg_add, F.mul_add, F.mul_neg]
      rw [F.add_assoc, ← F.add_assoc (F.neg b), F.add_comm (F.neg b) (F.mul x (evalPoly F ps x)),
          F.add_assoc (F.mul x (evalPoly F ps x)), ← F.add_assoc]

def ruffiniDiv {R : Type} (F : Field R) (r : R) : List R → List R × R
  | [] => ([], F.zero)
  | c :: cs =>
    let (q, rem) := ruffiniDiv F r cs
    (rem :: q, F.add c (F.mul r rem))

theorem ruffiniDiv_spec {R : Type} (F : Field R) (r : R) (p : List R) :
    (ruffiniDiv F r p).2 = evalPoly F p r ∧
    (∀ x, evalPoly F p x = F.add (F.mul (F.sub x r) (evalPoly F (ruffiniDiv F r p).1 x))
      (ruffiniDiv F r p).2) := by
  induction p with
  | nil => exact ⟨rfl, fun x => by simp [ruffiniDiv, evalPoly, F.mul_zero, F.zero_add]⟩
  | cons c cs ih =>
    obtain ⟨hrem, heval⟩ := ih
    simp only [ruffiniDiv, evalPoly]
    refine ⟨by rw [hrem], fun x => ?_⟩
    rw [heval x]
    let Q := evalPoly F (ruffiniDiv F r cs).1 x
    let rem := (ruffiniDiv F r cs).2
    change F.add c (F.mul x (F.add (F.mul (F.sub x r) Q) rem)) =
      F.add (F.mul (F.sub x r) (F.add rem (F.mul x Q))) (F.add c (F.mul r rem))
    have h2 : F.add (F.mul (F.sub x r) rem) (F.mul r rem) = F.mul x rem := by
      unfold Field.sub; rw [F.add_mul, F.neg_mul, F.add_assoc, F.neg_add, F.add_zero]
    rw [F.mul_add, F.mul_add]
    have hcomm : F.mul x (F.mul (F.sub x r) Q) = F.mul (F.sub x r) (F.mul x Q) := by
      rw [← F.mul_assoc, F.mul_comm x (F.sub x r), F.mul_assoc]
    have add4 : ∀ u v w t : R, F.add u (F.add v (F.add w t)) = F.add (F.add w v) (F.add u t) := by
      intro u v w t
      rw [F.add_comm w v, ← F.add_assoc v w t, ← F.add_assoc u, F.add_comm u (F.add v w),
          F.add_assoc (F.add v w) u t]
    rw [hcomm, ← h2]
    exact add4 c (F.mul (F.sub x r) (F.mul x Q)) (F.mul (F.sub x r) rem) (F.mul r rem)

theorem ruffiniDiv_trim {R : Type} (F : Field R) (r : R) (p : List R) :
    ∃ q : List R, (∀ x, evalPoly F q x = evalPoly F (ruffiniDiv F r p).1 x) ∧
      (p ≠ [] → q.length + 1 = p.length) := by
  induction p with
  | nil => exact ⟨[], fun _ => rfl, fun h => absurd rfl h⟩
  | cons c cs ih =>
    cases cs with
    | nil => exact ⟨[], fun _ => by simp [ruffiniDiv, evalPoly, F.mul_zero, F.add_zero], fun _ => rfl⟩
    | cons c2 cs2 =>
      obtain ⟨q, hq, hlen⟩ := ih
      have hqlen := hlen (List.cons_ne_nil c2 cs2)
      simp only [List.length_cons] at hqlen
      refine ⟨(ruffiniDiv F r (c2 :: cs2)).2 :: q, fun x => ?_, by simp; omega⟩
      simp [ruffiniDiv, evalPoly, hq x]

theorem poly_zero_of_roots {R : Type} (F : Field R) (xs : List R) (hnd : xs.Nodup)
    (p : List R) (hlen : p.length ≤ xs.length) (hroots : ∀ a ∈ xs, evalPoly F p a = F.zero) :
    ∀ x : R, evalPoly F p x = F.zero := by
  induction xs generalizing p with
  | nil =>
    simp only [List.length_nil] at hlen
    have hp : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hp; intro _; rfl
  | cons r rs ih =>
    rw [List.nodup_cons] at hnd
    cases p with
    | nil => intro _; rfl
    | cons c cs =>
      have hspec := ruffiniDiv_spec F r (c :: cs)
      obtain ⟨q, hqeval, hqlen⟩ := ruffiniDiv_trim F r (c :: cs)
      have hqlen' : q.length ≤ rs.length := by
        have h := hqlen (List.cons_ne_nil c cs); simp only [List.length_cons] at hlen h; omega
      have hrem0 : (ruffiniDiv F r (c :: cs)).2 = F.zero := by
        rw [hspec.1]; exact hroots r List.mem_cons_self
      have hfact : ∀ x, evalPoly F (c :: cs) x = F.mul (F.sub x r) (evalPoly F q x) := by
        intro x; rw [hspec.2 x, hrem0, F.add_zero, hqeval x]
      have hqroots : ∀ a ∈ rs, evalPoly F q a = F.zero := by
        intro a ha
        have hpa := hroots a (List.mem_cons_of_mem r ha)
        rw [hfact a] at hpa
        rcases F.mul_eq_zero hpa with hsub | hqa
        · have har : a = r := F.sub_eq_zero_iff.mp hsub
          subst har; exact absurd ha hnd.1
        · exact hqa
      have hq0 := ih hnd.2 q hqlen' hqroots
      intro x; rw [hfact x, hq0 x, F.mul_zero]

/-- Reed–Solomon encoder: evaluate message polynomial `p` at `n` distinct field points `α`. -/
def rsEncode {R : Type} {n : Nat} (F : Field R) (α : Fin n → R) (p : List R) : Fin n → R :=
  fun i => evalPoly F p (α i)

/-- **Reed–Solomon MDS Minimum Distance Theorem (1960)**:
    For any `n` distinct evaluation points `α : Fin n → R` and any two message
    polynomials `p, q` of length `≤ k` (`k ≤ n`) that are not identically equal on `R`,
    their Reed–Solomon codewords have Hamming distance at least `n - k + 1`,
    achieving the Singleton bound with equality. -/
theorem reed_solomon_mds {R : Type} [DecidableEq R] {n k : Nat}
    (F : Field R) (α : Fin n → R) (hinj : ∀ i j, α i = α j → i = j)
    (hkn : k ≤ n)
    (p q : List R) (hp : p.length ≤ k) (hq : q.length ≤ k)
    (hneq : ∃ x : R, evalPoly F p x ≠ evalPoly F q x) :
    n - k + 1 ≤ hammingDist (rsEncode F α p) (rsEncode F α q) := by
  -- Collect the list `agreeIdx` of indices `i : Fin n` where `rsEncode p i = rsEncode q i`
  let agreeIdx := (List.finRange n).filter (fun i => decide (rsEncode F α p i = rsEncode F α q i))
  have hpart : agreeIdx.length + hammingDist (rsEncode F α p) (rsEncode F α q) = n := by
    unfold hammingDist agreeIdx
    have aux : ∀ (l : List (Fin n)) (a : Nat),
        (l.filter (fun i => decide (rsEncode F α p i = rsEncode F α q i))).length +
        l.foldl (fun acc i => if rsEncode F α p i ≠ rsEncode F α q i then acc + 1 else acc) a =
        a + l.length := by
      intro l
      induction l with
      | nil => intro a; simp
      | cons i rest ih =>
        intro a; simp only [List.filter_cons, List.foldl_cons, List.length_cons]
        by_cases heq : rsEncode F α p i = rsEncode F α q i
        · have hne : (if rsEncode F α p i ≠ rsEncode F α q i then a + 1 else a) = a := by
            split
            · exact absurd heq ‹_›
            · rfl
          rw [hne]; simp only [heq, decide_true, ↓reduceIte, List.length_cons]
          have := ih a; omega
        · have hne : (if rsEncode F α p i ≠ rsEncode F α q i then a + 1 else a) = a + 1 := by
            split
            · rfl
            · exact absurd heq ‹_›
          rw [hne]; simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte]
          have := ih (a + 1); omega
    simpa using aux (List.finRange n) 0
  -- If `k ≤ agreeIdx.length`, then `polySub F p q` vanishes on `k` distinct points `α i`, contradiction!
  have hagree_lt : agreeIdx.length < k := by
    apply Classical.byContradiction
    intro hge
    have hk_le : k ≤ agreeIdx.length := by omega
    let roots := agreeIdx.map α
    have hroots_nd : roots.Nodup := by
      have hand : agreeIdx.Nodup := (List.nodup_finRange n).filter _
      have aux : ∀ (l : List (Fin n)), l.Nodup → (l.map α).Nodup := by
        intro l; induction l with
        | nil => intro _; exact List.nodup_nil
        | cons a t ih =>
          intro hnd; rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hnd.2⟩
          intro hm; rw [List.mem_map] at hm
          obtain ⟨b, hb, hab⟩ := hm
          have := hinj b a hab; subst this; exact hnd.1 hb
      exact aux agreeIdx hand
    have hsub_len : (polySub F p q).length ≤ roots.length := by
      have h1 := polySub_length_le F p q
      simp only [roots, List.length_map]; omega
    have hvanish : ∀ r ∈ roots, evalPoly F (polySub F p q) r = F.zero := by
      intro r hr
      rw [List.mem_map] at hr
      obtain ⟨i, hi, rfl⟩ := hr
      have hmem := (List.mem_filter.mp hi).2
      rw [decide_eq_true_eq] at hmem
      rw [evalPoly_polySub]
      exact F.sub_eq_zero_iff.mpr hmem
    obtain ⟨x0, hx0⟩ := hneq
    have h0 := poly_zero_of_roots F roots hroots_nd (polySub F p q) hsub_len hvanish x0
    rw [evalPoly_polySub] at h0
    exact hx0 (F.sub_eq_zero_iff.mp h0)
  omega

#print axioms hammingDist_triangle
#print axioms unique_decoding_radius
#print axioms singleton_bound
#print axioms reed_solomon_mds

end ComplexityTheory.ReedSolomonSingleton
