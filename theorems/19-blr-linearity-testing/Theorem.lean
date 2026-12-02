/-!
# Linearity Testing: The Blum–Luby–Rubinfeld (BLR) Test

Zero-dependency Lean 4 formalization of the Blum–Luby–Rubinfeld (BLR) Linearity
Testing Theorem (Blum–Luby–Rubinfeld 1990; sharp Fourier analysis by
Bellare–Coppersmith–Håstad–Kiwi–Sudan 1996):

  For every Boolean function `f : F₂^n → F₂`, let
    `failCount(f) = |{(x, y) ∈ F₂^n × F₂^n : f(x) ⊕ f(y) ≠ f(x ⊕ y)}|`.
  1. **Completeness (`blr_completeness`)**: If `f` is linear (`∃ S, ∀ x, f x = ⟨S, x⟩`),
     then `failCount(f) = 0`.
  2. **Sharp Soundness (`blr_soundness`)**: For *every* `f : F₂^n → F₂`, there exists
     `S ∈ F₂^n` such that
       `2^n · |{x ∈ F₂^n : f(x) ≠ ⟨S, x⟩}| ≤ failCount(f)`,
     equivalently `Pr_x[f(x) ≠ ⟨S, x⟩] ≤ Pr_{x, y}[f(x) ⊕ f(y) ≠ f(x ⊕ y)]`.

Proved completely from first principles via discrete Fourier analysis over `Int`:
- `char_orthogonality`: `∑_S χ_S(v) = if v = 0 then 2^n else 0`.
- `parseval`: `∑_S F̂(S)² = 4^n`.
- `blr_third_moment`: `∑_S F̂(S)³ = 2^n · (4^n - 2 · failCount(f))`.
- `blr_soundness`: combining Parseval and the third-moment identity with
  `M = max_S F̂(S)` yields `2^n · dist(f, ⟨S*, ·⟩) ≤ failCount(f)`.
-/

namespace ComplexityTheory.BLRLinearityTesting

/-! ## 1. Vectors over `F₂`, Inner Product, and Complete Enumeration -/

abbrev Vec (n : Nat) := Fin n → Bool

def vxor {n : Nat} (x y : Vec n) : Vec n :=
  fun i => xor (x i) (y i)

def flip {n : Nat} (a : Vec n) (i : Fin n) : Vec n :=
  fun j => if j = i then !(a j) else a j

theorem vxor_self {n : Nat} (x : Vec n) : vxor x x = fun _ => false := by
  funext i; simp [vxor]

theorem vxor_involutive {n : Nat} (x y : Vec n) : vxor (vxor x y) y = x := by
  funext i; simp only [vxor]; cases x i <;> cases y i <;> rfl

theorem flip_self {n : Nat} (a : Vec n) (i : Fin n) : flip a i i = !(a i) := by
  simp [flip]

theorem flip_ne {n : Nat} (a : Vec n) {i j : Fin n} (h : j ≠ i) : flip a i j = a j := by
  simp [flip, h]

theorem flip_involutive {n : Nat} (a : Vec n) (i : Fin n) : flip (flip a i) i = a := by
  funext j; by_cases h : j = i <;> simp [flip, h]

theorem flip_left_inj {n : Nat} (i : Fin n) {a₁ a₂ : Vec n}
    (h : flip a₁ i = flip a₂ i) : a₁ = a₂ := by
  have := congrArg (fun v => flip v i) h
  simpa [flip_involutive] using this

def consVec {n : Nat} (b : Bool) (v : Vec n) : Vec (n + 1) :=
  Fin.cases b v

theorem consVec_inj {n : Nat} {b₁ b₂ : Bool} {v₁ v₂ : Vec n}
    (h : consVec b₁ v₁ = consVec b₂ v₂) : b₁ = b₂ ∧ v₁ = v₂ := by
  constructor
  · exact congrFun h 0
  · funext i; exact congrFun h i.succ

def allVecs : (n : Nat) → List (Vec n)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => (allVecs n).map (consVec false) ++ (allVecs n).map (consVec true)

theorem allVecs_length : ∀ n, (allVecs n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by simp [allVecs, allVecs_length n, Nat.pow_succ, Nat.mul_two]

theorem mem_allVecs : ∀ {n} (v : Vec n), v ∈ allVecs n
  | 0, v => by
    simp only [allVecs, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | n + 1, v => by
    have hv : v = consVec (v 0) (fun i => v i.succ) := by
      funext j; refine Fin.cases rfl (fun _ => rfl) j
    rw [hv]
    simp only [allVecs, List.mem_append, List.mem_map]
    cases v 0
    · left; exact ⟨fun i => v i.succ, mem_allVecs _, rfl⟩
    · right; exact ⟨fun i => v i.succ, mem_allVecs _, rfl⟩

private theorem nodup_map_inj {α β : Type} {f : α → β}
    (hf : ∀ a₁ a₂, f a₁ = f a₂ → a₁ = a₂) {l : List α} (hl : l.Nodup) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hl.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨a', ha', heq⟩
    exact hl.1 (hf a' a heq ▸ ha')

theorem allVecs_nodup : ∀ n, (allVecs n).Nodup
  | 0 => by simp [allVecs]
  | n + 1 => by
    rw [allVecs, List.nodup_append]
    refine ⟨nodup_map_inj (fun _ _ h => (consVec_inj h).2) (allVecs_nodup n),
            nodup_map_inj (fun _ _ h => (consVec_inj h).2) (allVecs_nodup n), ?_⟩
    intro x hx y hy heq
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
    have hb := (consVec_inj heq).1
    cases hb

def dot : {n : Nat} → Vec n → Vec n → Bool
  | 0, _, _ => false
  | _ + 1, a, v => xor (a 0 && v 0) (dot (fun i => a i.succ) (fun i => v i.succ))

private theorem bool_and_xor_distrib (a x y : Bool) :
    (a && xor x y) = xor (a && x) (a && y) := by
  cases a <;> cases x <;> cases y <;> rfl

private theorem bool_xor_four (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem bool_xor_not_right (a b : Bool) : xor a (!b) = !(xor a b) := by
  cases a <;> cases b <;> rfl

theorem dot_xor_right : {n : Nat} → (a x y : Vec n) →
    dot a (vxor x y) = xor (dot a x) (dot a y)
  | 0, _, _, _ => rfl
  | _ + 1, a, x, y => by
    rw [dot, dot, dot]
    change xor (a 0 && xor (x 0) (y 0))
      (dot (fun i => a i.succ) (vxor (fun i => x i.succ) (fun i => y i.succ))) = _
    rw [dot_xor_right (fun i => a i.succ) (fun i => x i.succ) (fun i => y i.succ),
      bool_and_xor_distrib, bool_xor_four]

theorem dot_zero_right : {n : Nat} → (a : Vec n) →
    dot a (fun _ => false) = false
  | 0, _ => rfl
  | _ + 1, a => by
    simp [dot, dot_zero_right (fun i => a i.succ)]

theorem dot_flip_left : {n : Nat} → (a v : Vec n) → (i : Fin n) →
    v i = true → dot (flip a i) v = !(dot a v)
  | 0, _, _, i, _ => Fin.elim0 i
  | n + 1, a, v, i, hvi => by
    revert hvi
    refine Fin.cases ?_ ?_ i
    · intro hv0
      have htail : (fun j : Fin n => flip a 0 j.succ) = (fun j => a j.succ) := by
        funext j; exact flip_ne a (Fin.succ_ne_zero j)
      rw [dot, dot, flip_self, hv0, htail]
      simp
    · intro i' hvi'
      have h0 : flip a i'.succ 0 = a 0 := flip_ne a (Fin.succ_ne_zero i').symm
      have htail : (fun j : Fin n => flip a i'.succ j.succ) =
          flip (fun j => a j.succ) i' := by
        funext j
        by_cases h : j = i'
        · subst h; simp [flip]
        · have h' : j.succ ≠ i'.succ := fun heq => h (Fin.succ_inj.mp heq)
          simp [flip, h, h']
      rw [dot, dot, h0, htail, dot_flip_left (fun j => a j.succ) (fun j => v j.succ) i' hvi',
        bool_xor_not_right]

/-! ## 2. Integer Summation Helpers & Character Orthogonality -/

/-- Sum of an integer-valued function over a list. -/
def intSum {α : Type} (l : List α) (f : α → Int) : Int :=
  (l.map f).foldl (· + ·) 0

private theorem foldl_add_init (l : List Int) (init : Int) :
    l.foldl (· + ·) init = init + l.foldl (· + ·) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rw [ih (init + x), ih (0 + x)]
    omega

theorem intSum_nil {α : Type} (f : α → Int) : intSum [] f = 0 := rfl

theorem intSum_cons {α : Type} (a : α) (rest : List α) (f : α → Int) :
    intSum (a :: rest) f = f a + intSum rest f := by
  simp only [intSum, List.map_cons, List.foldl_cons]
  rw [foldl_add_init]
  omega

theorem intSum_append {α : Type} (l₁ l₂ : List α) (f : α → Int) :
    intSum (l₁ ++ l₂) f = intSum l₁ f + intSum l₂ f := by
  induction l₁ with
  | nil => simp [intSum_nil]
  | cons a rest ih =>
    rw [List.cons_append, intSum_cons, intSum_cons, ih]; omega

theorem intSum_congr {α : Type} {l : List α} {f g : α → Int}
    (h : ∀ a ∈ l, f a = g a) : intSum l f = intSum l g := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rw [intSum_cons, intSum_cons, h a (List.mem_cons_self ..),
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem intSum_add {α : Type} (l : List α) (f g : α → Int) :
    intSum l (fun a => f a + g a) = intSum l f + intSum l g := by
  induction l with
  | nil => simp [intSum_nil]
  | cons a rest ih =>
    rw [intSum_cons, intSum_cons, intSum_cons, ih]; omega

theorem intSum_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    intSum l (fun a => c * f a) = c * intSum l f := by
  induction l with
  | nil => simp [intSum_nil]
  | cons a rest ih =>
    rw [intSum_cons, intSum_cons, ih, Int.mul_add]

theorem intSum_mul_right {α : Type} (l : List α) (f : α → Int) (c : Int) :
    intSum l (fun a => f a * c) = intSum l f * c := by
  induction l with
  | nil => simp [intSum_nil]
  | cons a rest ih =>
    rw [intSum_cons, intSum_cons, ih, Int.add_mul]

theorem intSum_const {α : Type} (l : List α) (c : Int) :
    intSum l (fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp [intSum_nil]
  | cons a rest ih =>
    rw [intSum_cons, ih, List.length_cons, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

theorem intSum_swap {α β : Type} (A : List α) (B : List β) (f : α → β → Int) :
    intSum A (fun a => intSum B (fun b => f a b)) =
    intSum B (fun b => intSum A (fun a => f a b)) := by
  induction A with
  | nil =>
    simp only [intSum_nil]
    induction B with
    | nil => rfl
    | cons b rest ih => rw [intSum_cons, ← ih]; omega
  | cons a rest ih =>
    rw [intSum_cons, ih]
    have hstep : ∀ (L : List β),
        intSum L (fun b => f a b) + intSum L (fun b => intSum rest (fun a' => f a' b)) =
        intSum L (fun b => f a b + intSum rest (fun a' => f a' b)) :=
      fun L => (intSum_add L _ _).symm
    rw [hstep B]
    apply intSum_congr
    intro b _
    rw [intSum_cons]

theorem intSum_le {α : Type} {l : List α} {f g : α → Int}
    (h : ∀ a ∈ l, f a ≤ g a) : intSum l f ≤ intSum l g := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a rest ih =>
    rw [intSum_cons, intSum_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem intSum_eq_single {α : Type} {l : List α} (hNodup : l.Nodup)
    {a₀ : α} (ha₀ : a₀ ∈ l) {f : α → Int} (hzero : ∀ a ∈ l, a ≠ a₀ → f a = 0) :
    intSum l f = f a₀ := by
  induction l with
  | nil => cases ha₀
  | cons a rest ih =>
    rw [List.nodup_cons] at hNodup
    rw [intSum_cons]
    by_cases h : a = a₀
    · subst h
      have hrest : intSum rest f = 0 := by
        have h0 := intSum_congr (l := rest) (f := f) (g := fun _ => 0)
          (fun x hx => hzero x (List.mem_cons_of_mem a hx) (fun heq => hNodup.1 (heq ▸ hx)))
        rw [h0, intSum_const]; simp
      omega
    · have hf0 : f a = 0 := hzero a (List.mem_cons_self ..) h
      have ha₀' : a₀ ∈ rest := by
        rcases List.mem_cons.mp ha₀ with rfl | hmem
        · exact absurd rfl h
        · exact hmem
      rw [hf0, ih hNodup.2 ha₀' (fun x hx hne => hzero x (List.mem_cons_of_mem a hx) hne)]
      omega

/-- Sign encoding `false ↦ +1`, `true ↦ -1`. -/
def sgn (b : Bool) : Int := if b then -1 else 1

theorem sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> rfl

theorem sgn_sq (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> rfl

theorem sgn_not (b : Bool) : sgn (!b) = - sgn b := by
  cases b <;> rfl

/-- Boolean character `χ_S(x) = (-1)^{⟨S, x⟩}`. -/
def chi {n : Nat} (S x : Vec n) : Int :=
  sgn (dot S x)

theorem chi_xor {n : Nat} (S x y : Vec n) :
    chi S (vxor x y) = chi S x * chi S y := by
  simp only [chi, dot_xor_right, sgn_xor]

private theorem intSum_sgn_eq_count {α : Type} (l : List α) (p : α → Bool) :
    intSum l (fun a => sgn (p a)) =
    (l.length : Int) - 2 * ((l.filter p).length : Int) := by
  induction l with
  | nil => simp [intSum_nil]
  | cons a rest ih =>
    rw [intSum_cons, ih, List.length_cons, List.filter_cons]
    cases p a <;> simp [sgn] <;> omega

private theorem nodup_le_length_of_inj {α β : Type}
    (A : List α) (B : List β) (f : α → β)
    (hA : A.Nodup)
    (hmem : ∀ a ∈ A, f a ∈ B)
    (hinj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, f a₁ = f a₂ → a₁ = a₂) :
    A.length ≤ B.length := by
  induction A generalizing B with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hA
    have haB : f a ∈ B := hmem a (List.mem_cons_self ..)
    have ⟨B₁, B₂, hB⟩ := List.append_of_mem haB
    have hrest : rest.length ≤ (B₁ ++ B₂).length := by
      apply ih (B₁ ++ B₂) hA.2
      · intro a' ha'
        have hmem' : f a' ∈ B := hmem a' (List.mem_cons_of_mem a ha')
        rw [hB] at hmem'
        simp only [List.mem_append, List.mem_cons] at hmem' ⊢
        rcases hmem' with h1 | hEq | h2
        · exact Or.inl h1
        · exact absurd (hinj a' (List.mem_cons_of_mem a ha') a (List.mem_cons_self ..) hEq)
            (fun heq => hA.1 (heq ▸ ha'))
        · exact Or.inr h2
      · intro a₁ h1 a₂ h2 heq
        exact hinj a₁ (List.mem_cons_of_mem a h1) a₂ (List.mem_cons_of_mem a h2) heq
    rw [hB]
    simp only [List.length_append, List.length_cons] at hrest ⊢
    omega

private theorem filter_length_add_not {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun a => !(p a))).length = l.length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp <;> omega

/-- **Character Orthogonality (Zero Case)**: `∑_{S ∈ F₂^n} χ_S(0) = 2^n`. -/
theorem char_orthogonality_zero {n : Nat} :
    intSum (allVecs n) (fun S => chi S (fun _ => false)) = ((2 ^ n : Nat) : Int) := by
  have h1 : intSum (allVecs n) (fun S => chi S (fun _ => false)) =
      intSum (allVecs n) (fun _ => 1) := by
    apply intSum_congr; intro S _; simp [chi, dot_zero_right, sgn]
  rw [h1, intSum_const, allVecs_length, Int.mul_one]

/-- **Character Orthogonality (Nonzero Case)**: for `v ≠ 0`, `∑_{S ∈ F₂^n} χ_S(v) = 0`. -/
theorem char_orthogonality_ne_zero {n : Nat} {v : Vec n} (hv : v ≠ (fun _ => false)) :
    intSum (allVecs n) (fun S => chi S v) = 0 := by
  have hpos : ∃ i : Fin n, v i = true := by
    apply Classical.byContradiction
    intro hno
    apply hv
    funext i
    cases h : v i
    · rfl
    · exact absurd ⟨i, h⟩ hno
  rcases hpos with ⟨i, hvi⟩
  have heq : ((allVecs n).filter (fun S => !(dot S v))).length =
      ((allVecs n).filter (fun S => dot S v)).length := by
    apply Nat.le_antisymm
    · apply nodup_le_length_of_inj _ _ (fun S => flip S i) ((allVecs_nodup n).filter _)
      · intro S hS; rw [List.mem_filter] at hS ⊢
        exact ⟨mem_allVecs _, by rw [dot_flip_left S v i hvi]; exact hS.2⟩
      · intro S₁ _ S₂ _ h; exact flip_left_inj i h
    · apply nodup_le_length_of_inj _ _ (fun S => flip S i) ((allVecs_nodup n).filter _)
      · intro S hS; rw [List.mem_filter] at hS ⊢
        exact ⟨mem_allVecs _, by rw [dot_flip_left S v i hvi, Bool.not_not]; exact hS.2⟩
      · intro S₁ _ S₂ _ h; exact flip_left_inj i h
  have hsum := filter_length_add_not (allVecs n) (fun S => dot S v)
  simp only [chi]
  rw [intSum_sgn_eq_count (allVecs n) (fun S => dot S v)]
  omega

/-! ## 3. Fourier Coefficients, Parseval, and the BLR Third-Moment Identity -/

/-- Unnormalized Fourier coefficient `F̂(S) = ∑_{x ∈ F₂^n} (-1)^{f(x) ⊕ ⟨S, x⟩}`. -/
def fourierHat {n : Nat} (f : Vec n → Bool) (S : Vec n) : Int :=
  intSum (allVecs n) (fun x => sgn (f x) * chi S x)

/-- Hamming distance `|{x ∈ F₂^n : f(x) ≠ ⟨S, x⟩}|` between `f` and the linear function `⟨S, ·⟩`. -/
def linearDist {n : Nat} (f : Vec n → Bool) (S : Vec n) : Nat :=
  ((allVecs n).filter (fun x => xor (f x) (dot S x))).length

theorem fourierHat_eq_dist {n : Nat} (f : Vec n → Bool) (S : Vec n) :
    fourierHat f S = ((2 ^ n : Nat) : Int) - 2 * (linearDist f S : Int) := by
  have h1 : fourierHat f S = intSum (allVecs n) (fun x => sgn (xor (f x) (dot S x))) := by
    apply intSum_congr; intro x _; simp [chi, sgn_xor]
  rw [h1, intSum_sgn_eq_count, allVecs_length]
  rfl

/-- **Parseval's Identity (Integer Form)**:
    `∑_{S ∈ F₂^n} F̂(S)² = (2^n)²`. -/
theorem parseval {n : Nat} (f : Vec n → Bool) :
    intSum (allVecs n) (fun S => fourierHat f S * fourierHat f S) =
    ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) := by
  have hexp : intSum (allVecs n) (fun S => fourierHat f S * fourierHat f S) =
      intSum (allVecs n) (fun x => intSum (allVecs n) (fun y =>
        (sgn (f x) * sgn (f y)) * intSum (allVecs n) (fun S => chi S (vxor x y)))) := by
    have h1 : ∀ S, fourierHat f S * fourierHat f S =
        intSum (allVecs n) (fun x => intSum (allVecs n) (fun y =>
          (sgn (f x) * sgn (f y)) * chi S (vxor x y))) := by
      intro S
      simp only [fourierHat]
      rw [← intSum_mul_right]
      apply intSum_congr; intro x _
      rw [← intSum_mul_left]
      apply intSum_congr; intro y _
      rw [chi_xor]
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [intSum_congr (fun S _ => h1 S)]
    rw [intSum_swap (allVecs n) (allVecs n)]
    apply intSum_congr; intro x _
    rw [intSum_swap (allVecs n) (allVecs n)]
    apply intSum_congr; intro y _
    rw [intSum_mul_left]
  rw [hexp]
  have hinner : ∀ x : Vec n,
      intSum (allVecs n) (fun y =>
        (sgn (f x) * sgn (f y)) * intSum (allVecs n) (fun S => chi S (vxor x y))) =
      ((2 ^ n : Nat) : Int) := by
    intro x
    have hsing := intSum_eq_single (allVecs_nodup n) (mem_allVecs x)
      (f := fun y => (sgn (f x) * sgn (f y)) * intSum (allVecs n) (fun S => chi S (vxor x y))) ?_
    · rw [hsing, vxor_self, char_orthogonality_zero, sgn_sq, Int.one_mul]
    · intro y _ hne
      have hvne : vxor x y ≠ (fun _ => false) := by
        intro heq
        apply hne
        funext i
        have hi := congrFun heq i
        simp only [vxor] at hi
        cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at hi ⊢
      rw [char_orthogonality_ne_zero hvne, Int.mul_zero]
  rw [intSum_congr (fun x _ => hinner x), intSum_const, allVecs_length]

/-- Number of BLR test failures `|{(x, y) ∈ F₂^n × F₂^n : f(x) ⊕ f(y) ≠ f(x ⊕ y)}|`. -/
def blrFailCount {n : Nat} (f : Vec n → Bool) : Nat :=
  ((allVecs n).map (fun x =>
    ((allVecs n).filter (fun y => xor (xor (f x) (f y)) (f (vxor x y)))).length)).sum

private theorem intSum_nat_sum {α : Type} (l : List α) (g : α → Nat) :
    intSum l (fun a => (g a : Int)) = ((l.map g).sum : Int) := by
  induction l with
  | nil => simp [intSum_nil]
  | cons a rest ih =>
    rw [intSum_cons, ih, List.map_cons, List.sum_cons, Int.natCast_add]

/-- **BLR Third-Moment Identity (Integer Form)**:
    `∑_{S ∈ F₂^n} F̂(S)³ = 2^n · ((2^n)² - 2 · blrFailCount(f))`. -/
theorem blr_third_moment {n : Nat} (f : Vec n → Bool) :
    intSum (allVecs n) (fun S => fourierHat f S * (fourierHat f S * fourierHat f S)) =
    ((2 ^ n : Nat) : Int) * (((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) - 2 * (blrFailCount f : Int)) := by
  have hexp : intSum (allVecs n) (fun S => fourierHat f S * (fourierHat f S * fourierHat f S)) =
      intSum (allVecs n) (fun x => intSum (allVecs n) (fun y => intSum (allVecs n) (fun z =>
        (sgn (f x) * sgn (f y) * sgn (f z)) *
          intSum (allVecs n) (fun S => chi S (vxor (vxor x y) z))))) := by
    have h1 : ∀ S, fourierHat f S * (fourierHat f S * fourierHat f S) =
        intSum (allVecs n) (fun x => intSum (allVecs n) (fun y => intSum (allVecs n) (fun z =>
          (sgn (f x) * sgn (f y) * sgn (f z)) * chi S (vxor (vxor x y) z)))) := by
      intro S
      simp only [fourierHat]
      rw [← intSum_mul_right]
      apply intSum_congr; intro x _
      have hprod : intSum (allVecs n) (fun y => sgn (f y) * chi S y) *
          intSum (allVecs n) (fun z => sgn (f z) * chi S z) =
          intSum (allVecs n) (fun y => (sgn (f y) * chi S y) *
            intSum (allVecs n) (fun z => sgn (f z) * chi S z)) :=
        (intSum_mul_right _ _ _).symm
      rw [hprod, ← intSum_mul_left]
      apply intSum_congr; intro y _
      rw [← Int.mul_assoc, ← intSum_mul_left]
      apply intSum_congr; intro z _
      rw [chi_xor, chi_xor]
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [intSum_congr (fun S _ => h1 S)]
    rw [intSum_swap (allVecs n) (allVecs n)]
    apply intSum_congr; intro x _
    rw [intSum_swap (allVecs n) (allVecs n)]
    apply intSum_congr; intro y _
    rw [intSum_swap (allVecs n) (allVecs n)]
    apply intSum_congr; intro z _
    rw [intSum_mul_left]
  rw [hexp]
  have hinner : ∀ x y : Vec n,
      intSum (allVecs n) (fun z =>
        (sgn (f x) * sgn (f y) * sgn (f z)) *
          intSum (allVecs n) (fun S => chi S (vxor (vxor x y) z))) =
      ((2 ^ n : Nat) : Int) * sgn (xor (xor (f x) (f y)) (f (vxor x y))) := by
    intro x y
    have hsing := intSum_eq_single (allVecs_nodup n) (mem_allVecs (vxor x y))
      (f := fun z => (sgn (f x) * sgn (f y) * sgn (f z)) *
        intSum (allVecs n) (fun S => chi S (vxor (vxor x y) z))) ?_
    · rw [hsing, vxor_self, char_orthogonality_zero, sgn_xor, sgn_xor, Int.mul_comm]
    · intro z _ hne
      have hvne : vxor (vxor x y) z ≠ (fun _ => false) := by
        intro heq
        apply hne
        funext i
        have hi := congrFun heq i
        simp only [vxor] at hi ⊢
        cases hxy : xor (x i) (y i) <;> cases hz : z i <;> simp [hxy, hz] at hi ⊢
      rw [char_orthogonality_ne_zero hvne, Int.mul_zero]
  have hstep : intSum (allVecs n) (fun x => intSum (allVecs n) (fun y =>
      intSum (allVecs n) (fun z =>
        (sgn (f x) * sgn (f y) * sgn (f z)) *
          intSum (allVecs n) (fun S => chi S (vxor (vxor x y) z))))) =
      ((2 ^ n : Nat) : Int) *
        intSum (allVecs n) (fun x => intSum (allVecs n) (fun y =>
          sgn (xor (xor (f x) (f y)) (f (vxor x y))))) := by
    rw [← intSum_mul_left]
    apply intSum_congr; intro x _
    rw [← intSum_mul_left]
    apply intSum_congr; intro y _
    exact hinner x y
  rw [hstep]
  congr 1
  have hy : ∀ x : Vec n,
      intSum (allVecs n) (fun y => sgn (xor (xor (f x) (f y)) (f (vxor x y)))) =
      ((2 ^ n : Nat) : Int) + (-2) *
        (((allVecs n).filter (fun y => xor (xor (f x) (f y)) (f (vxor x y)))).length : Int) := by
    intro x
    rw [intSum_sgn_eq_count, allVecs_length]
    omega
  rw [intSum_congr (fun x _ => hy x), intSum_add, intSum_const, allVecs_length,
      intSum_mul_left, intSum_nat_sum]
  change ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) + (-2) * (blrFailCount f : Int) = _
  omega

/-! ## 4. Main Theorems: BLR Completeness and Sharp Soundness -/

/-- **BLR Completeness**:
    Every linear function `f(x) = ⟨S, x⟩` passes the BLR test with probability `1`
    (`blrFailCount f = 0`). -/
theorem blr_completeness {n : Nat} {f : Vec n → Bool}
    (hlin : ∃ S : Vec n, ∀ x : Vec n, f x = dot S x) :
    blrFailCount f = 0 := by
  rcases hlin with ⟨S, hS⟩
  have hzero : ∀ (L : List (Vec n)),
      (L.map (fun x =>
        ((allVecs n).filter (fun y => xor (xor (f x) (f y)) (f (vxor x y)))).length)).sum = 0 := by
    intro L
    induction L with
    | nil => rfl
    | cons x rest ih =>
      simp only [List.map_cons, List.sum_cons, ih, Nat.add_zero]
      have hnil : (allVecs n).filter (fun y => xor (xor (f x) (f y)) (f (vxor x y))) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y _
        rw [hS x, hS y, hS (vxor x y), dot_xor_right]
        cases dot S x <;> cases dot S y <;> simp
      rw [hnil]; rfl
  exact hzero (allVecs n)

private theorem exists_max_in_nonempty {α : Type} :
    ∀ (l : List α), l ≠ [] → ∀ (g : α → Int), ∃ a₀ ∈ l, ∀ a ∈ l, g a ≤ g a₀
  | [], hne, _ => absurd rfl hne
  | [a], _, _ => ⟨a, List.mem_cons_self .., fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx; exact Int.le_refl _⟩
  | a :: b :: rest, _, g => by
    rcases exists_max_in_nonempty (b :: rest) (List.cons_ne_nil _ _) g with ⟨m, hm, hmax⟩
    by_cases h : g a ≤ g m
    · refine ⟨m, List.mem_cons_of_mem a hm, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h
      · exact hmax x hx'
    · refine ⟨a, List.mem_cons_self .., fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Int.le_refl _
      · exact Int.le_trans (hmax x hx') (by omega)

/-- **BLR Sharp Soundness Theorem (1990 / 1996)**:
    For every Boolean function `f : F₂^n → F₂`, there exists a linear function
    `x ↦ ⟨S, x⟩` whose Hamming distance to `f` satisfies
      `2^n · |{x : f(x) ≠ ⟨S, x⟩}| ≤ |{(x, y) : f(x) ⊕ f(y) ≠ f(x ⊕ y)}|`,
    i.e., `Pr_x[f(x) ≠ ⟨S, x⟩] ≤ Pr_{x, y}[f(x) ⊕ f(y) ≠ f(x ⊕ y)]`. -/
theorem blr_soundness {n : Nat} (f : Vec n → Bool) :
    ∃ S : Vec n, 2 ^ n * linearDist f S ≤ blrFailCount f := by
  have hne : allVecs n ≠ [] := by
    intro hemp
    have hlen := allVecs_length n
    rw [hemp, List.length_nil] at hlen
    have hpos := Nat.two_pow_pos n
    omega
  rcases exists_max_in_nonempty (allVecs n) hne (fourierHat f) with ⟨Sstar, _, hmax⟩
  refine ⟨Sstar, ?_⟩
  have hle_sum :
      intSum (allVecs n) (fun S => fourierHat f S * (fourierHat f S * fourierHat f S)) ≤
      fourierHat f Sstar * intSum (allVecs n) (fun S => fourierHat f S * fourierHat f S) := by
    rw [← intSum_mul_left]
    apply intSum_le
    intro S hS
    have hsq : 0 ≤ fourierHat f S * fourierHat f S := by
      cases fourierHat f S with
      | ofNat m => exact Int.natCast_nonneg (m * m)
      | negSucc m => exact Int.natCast_nonneg ((m + 1) * (m + 1))
    exact Int.mul_le_mul_of_nonneg_right (hmax S hS) hsq
  rw [blr_third_moment f, parseval f, fourierHat_eq_dist f Sstar] at hle_sum
  have hpow_pos : (0 : Int) < ((2 ^ n : Nat) : Int) := by
    have := Nat.two_pow_pos n; omega
  have hstep :
      ((2 ^ n : Nat) : Int) *
        (((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) - 2 * (blrFailCount f : Int)) ≤
      ((2 ^ n : Nat) : Int) *
        ((((2 ^ n : Nat) : Int) - 2 * (linearDist f Sstar : Int)) * ((2 ^ n : Nat) : Int)) := by
    calc ((2 ^ n : Nat) : Int) *
            (((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) - 2 * (blrFailCount f : Int))
        ≤ (((2 ^ n : Nat) : Int) - 2 * (linearDist f Sstar : Int)) *
            (((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int)) := hle_sum
      _ = ((2 ^ n : Nat) : Int) *
            ((((2 ^ n : Nat) : Int) - 2 * (linearDist f Sstar : Int)) * ((2 ^ n : Nat) : Int)) := by
          simp only [Int.mul_assoc, Int.mul_comm]
  have hcancel :
      ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) - 2 * (blrFailCount f : Int) ≤
      (((2 ^ n : Nat) : Int) - 2 * (linearDist f Sstar : Int)) * ((2 ^ n : Nat) : Int) :=
    Int.le_of_mul_le_mul_left hstep hpow_pos
  have hexp :
      (((2 ^ n : Nat) : Int) - 2 * (linearDist f Sstar : Int)) * ((2 ^ n : Nat) : Int) =
      ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) -
        2 * (((2 ^ n : Nat) : Int) * (linearDist f Sstar : Int)) := by
    rw [Int.sub_mul]
    simp only [Int.mul_left_comm, Int.mul_comm]
  rw [hexp] at hcancel
  have hint : ((2 ^ n * linearDist f Sstar : Nat) : Int) ≤ (blrFailCount f : Int) := by
    rw [Int.natCast_mul]
    omega
  exact Int.ofNat_le.mp hint

#print axioms char_orthogonality_zero
#print axioms char_orthogonality_ne_zero
#print axioms parseval
#print axioms blr_third_moment
#print axioms blr_completeness
#print axioms blr_soundness

end ComplexityTheory.BLRLinearityTesting
