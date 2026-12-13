/-
  Theorem 149: CHSH Bell Inequality & Tsirelson's 2√2 Quantum Bound (1969 / 1980)
  ===============================================================================
  Zero-dependency pure Lean 4 formalization (`leanprover/lean4:v4.36.0`).

  Formalizes both the classical local-hidden-variable limit and the exact quantum
  Tsirelson upper bound for the Clauser–Horne–Shimony–Holt (CHSH) game:
    1. `chsh_deterministic_bound` & `chsh_lhv_bound` (CHSH 1969):
       Every deterministic local strategy `a₀, a₁, b₀, b₁ ∈ {-1, +1}` satisfies
       `|a₀ b₀ + a₀ b₁ + a₁ b₀ - a₁ b₁| ≤ 2`, and every convex combination
       (finite local hidden variable distribution with weights `w_i ≥ 0`,
       total weight `W`) satisfies `|∑_i w_i S(i)| ≤ 2 W`.
    2. `tsirelson_quantum_bound` (Tsirelson 1980):
       For any quantum vector representation `u₀, u₁, v₀, v₁ : Fin d → Int` with
       `‖u₀‖² = ‖u₁‖² = N_A` and `‖v₀‖² = ‖v₁‖² = N_B`, the CHSH correlation
       `S = ⟨u₀, v₀⟩ + ⟨u₀, v₁⟩ + ⟨u₁, v₀⟩ - ⟨u₁, v₁⟩` satisfies the exact
       Tsirelson bound `S^2 ≤ 8 * N_A * N_B` (equivalently `|S| / √(N_A N_B) ≤ 2√2`),
       proved via Cauchy–Schwarz and the parallelogram law in arbitrary dimension `d`.
    3. `tsirelson_tight_witness`:
       Explicit 2D quantum strategy achieving exact equality `S^2 = 8 * N_A * N_B`
       (`S = 4`, `N_A = 1`, `N_B = 2`), strictly violating the classical bound `2`.
-/

namespace ComplexityTheory.CHSHTsirelson

/-! ### 1. Classical CHSH Bell Inequality (1969) -/

/-- CHSH correlation expression for four `±1` outcomes. -/
def chshVal (a₀ a₁ b₀ b₁ : Int) : Int :=
  a₀ * b₀ + a₀ * b₁ + a₁ * b₀ - a₁ * b₁

/-- **Deterministic CHSH Bound**:
    For all `a₀, a₁, b₀, b₁ ∈ {-1, +1}`, `-2 ≤ a₀b₀ + a₀b₁ + a₁b₀ - a₁b₁ ≤ 2`. -/
theorem chsh_deterministic_bound (a₀ a₁ b₀ b₁ : Int)
    (ha₀ : a₀ = 1 ∨ a₀ = -1) (ha₁ : a₁ = 1 ∨ a₁ = -1)
    (hb₀ : b₀ = 1 ∨ b₀ = -1) (hb₁ : b₁ = 1 ∨ b₁ = -1) :
    -2 ≤ chshVal a₀ a₁ b₀ b₁ ∧ chshVal a₀ a₁ b₀ b₁ ≤ 2 := by
  unfold chshVal
  rcases ha₀ with rfl | rfl <;> rcases ha₁ with rfl | rfl <;>
    rcases hb₀ with rfl | rfl <;> rcases hb₁ with rfl | rfl <;> decide

/-- **CHSH Local Hidden Variable (LHV) Bell Inequality (1969)**:
    For any finite hidden-variable distribution with non-negative integer weights
    `w : Fin m → Int` summing to `W`, the weighted CHSH correlation satisfies
    `-2 * W ≤ ∑_i w_i * chshVal(a₀ i, a₁ i, b₀ i, b₁ i) ≤ 2 * W`. -/
theorem chsh_lhv_bound {m : Nat} (w a₀ a₁ b₀ b₁ : Fin m → Int)
    (hw : ∀ i, 0 ≤ w i)
    (ha₀ : ∀ i, a₀ i = 1 ∨ a₀ i = -1) (ha₁ : ∀ i, a₁ i = 1 ∨ a₁ i = -1)
    (hb₀ : ∀ i, b₀ i = 1 ∨ b₀ i = -1) (hb₁ : ∀ i, b₁ i = 1 ∨ b₁ i = -1) :
    -2 * ((List.finRange m).foldl (fun acc i => acc + w i) 0) ≤
      (List.finRange m).foldl (fun acc i => acc + w i * chshVal (a₀ i) (a₁ i) (b₀ i) (b₁ i)) 0 ∧
    (List.finRange m).foldl (fun acc i => acc + w i * chshVal (a₀ i) (a₁ i) (b₀ i) (b₁ i)) 0 ≤
      2 * ((List.finRange m).foldl (fun acc i => acc + w i) 0) := by
  have aux : ∀ (l : List (Fin m)) (accW accS : Int),
      -2 * accW ≤ accS ∧ accS ≤ 2 * accW →
      -2 * (l.foldl (fun acc i => acc + w i) accW) ≤
        l.foldl (fun acc i => acc + w i * chshVal (a₀ i) (a₁ i) (b₀ i) (b₁ i)) accS ∧
      l.foldl (fun acc i => acc + w i * chshVal (a₀ i) (a₁ i) (b₀ i) (b₁ i)) accS ≤
        2 * (l.foldl (fun acc i => acc + w i) accW) := by
    intro l; induction l with
    | nil => intro _ _ h; exact h
    | cons i rest ih =>
      intro accW accS ⟨hlo, hhi⟩
      simp only [List.foldl_cons]
      apply ih
      obtain ⟨hdet_lo, hdet_hi⟩ := chsh_deterministic_bound (a₀ i) (a₁ i) (b₀ i) (b₁ i)
        (ha₀ i) (ha₁ i) (hb₀ i) (hb₁ i)
      have hwi := hw i
      have h1 := Int.mul_le_mul_of_nonneg_left hdet_lo hwi
      have h2 := Int.mul_le_mul_of_nonneg_left hdet_hi hwi
      constructor <;> omega
  exact aux (List.finRange m) 0 0 (by omega)

/-! ### 2. Exact Vector Algebra & Tsirelson's `2√2` Quantum Bound (1980) -/

def dot {d : Nat} (u v : Fin d → Int) : Int :=
  (List.finRange d).foldl (fun acc i => acc + u i * v i) 0

def normSq {d : Nat} (u : Fin d → Int) : Int := dot u u

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a := by omega
    have h2 := Int.mul_nonneg hneg hneg
    rwa [Int.neg_mul_neg] at h2

theorem foldl_int_shift {Alpha : Type} (l : List Alpha) (f : Alpha → Int) (a : Int) :
    l.foldl (fun acc x => acc + f x) a = a + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (a + f x), ih (f x), Int.add_assoc]

theorem finSum_add {d : Nat} (f g : Fin d → Int) :
    (List.finRange d).foldl (fun acc i => acc + (f i + g i)) 0 =
    (List.finRange d).foldl (fun acc i => acc + f i) 0 +
    (List.finRange d).foldl (fun acc i => acc + g i) 0 := by
  have aux : ∀ (l : List (Fin d)),
      l.foldl (fun acc i => acc + (f i + g i)) 0 =
      l.foldl (fun acc i => acc + f i) 0 + l.foldl (fun acc i => acc + g i) 0 := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldl_cons, Int.zero_add]
      rw [foldl_int_shift xs (fun y => f y + g y), foldl_int_shift xs f, foldl_int_shift xs g, ih]
      omega
  exact aux _

theorem finSum_sub {d : Nat} (f g : Fin d → Int) :
    (List.finRange d).foldl (fun acc i => acc + (f i - g i)) 0 =
    (List.finRange d).foldl (fun acc i => acc + f i) 0 -
    (List.finRange d).foldl (fun acc i => acc + g i) 0 := by
  have aux : ∀ (l : List (Fin d)),
      l.foldl (fun acc i => acc + (f i - g i)) 0 =
      l.foldl (fun acc i => acc + f i) 0 - l.foldl (fun acc i => acc + g i) 0 := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldl_cons, Int.zero_add]
      rw [foldl_int_shift xs (fun y => f y - g y), foldl_int_shift xs f, foldl_int_shift xs g, ih]
      omega
  exact aux _

theorem finSum_mul_const {d : Nat} (c : Int) (f : Fin d → Int) :
    (List.finRange d).foldl (fun acc i => acc + c * f i) 0 =
    c * (List.finRange d).foldl (fun acc i => acc + f i) 0 := by
  have aux : ∀ (l : List (Fin d)),
      l.foldl (fun acc i => acc + c * f i) 0 = c * l.foldl (fun acc i => acc + f i) 0 := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, Int.zero_add]
      rw [foldl_int_shift xs (fun y => c * f y), foldl_int_shift xs f, ih, Int.mul_add]
  exact aux _

theorem finSum_nonneg {d : Nat} (f : Fin d → Int) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ (List.finRange d).foldl (fun acc i => acc + f i) 0 := by
  have aux : ∀ (l : List (Fin d)) (a : Int), 0 ≤ a →
      0 ≤ l.foldl (fun acc i => acc + f i) a := by
    intro l; induction l with
    | nil => intro _ ha; exact ha
    | cons x xs ih =>
      intro a ha; simp only [List.foldl_cons]
      exact ih (a + f x) (by have := hf x; omega)
  exact aux _ 0 (Int.le_refl 0)

theorem dot_add_right {d : Nat} (u v w : Fin d → Int) :
    dot u (fun i => v i + w i) = dot u v + dot u w := by
  unfold dot
  have hrew : (fun i => u i * (v i + w i)) = (fun i => u i * v i + u i * w i) := by
    funext i; rw [Int.mul_add]
  change (List.finRange d).foldl (fun acc i => acc + u i * (v i + w i)) 0 = _
  rw [show (fun acc i => acc + u i * (v i + w i)) = (fun acc i => acc + (u i * v i + u i * w i)) from
    by funext acc i; rw [Int.mul_add]]
  exact finSum_add (fun i => u i * v i) (fun i => u i * w i)

theorem dot_sub_right {d : Nat} (u v w : Fin d → Int) :
    dot u (fun i => v i - w i) = dot u v - dot u w := by
  unfold dot
  rw [show (fun acc i => acc + u i * (v i - w i)) = (fun acc i => acc + (u i * v i - u i * w i)) from
    by funext acc i; rw [Int.mul_sub]]
  exact finSum_sub (fun i => u i * v i) (fun i => u i * w i)

/-- Exact parallelogram law in `ℤ^d`: `‖v₀ + v₁‖² + ‖v₀ - v₁‖² = 2 ‖v₀‖² + 2 ‖v₁‖²`. -/
theorem parallelogram_law {d : Nat} (v₀ v₁ : Fin d → Int) :
    normSq (fun i => v₀ i + v₁ i) + normSq (fun i => v₀ i - v₁ i) =
    2 * normSq v₀ + 2 * normSq v₁ := by
  unfold normSq dot
  rw [← finSum_add, ← finSum_mul_const, ← finSum_mul_const, ← finSum_add]
  congr 1; funext acc i
  have hpt : (v₀ i + v₁ i) * (v₀ i + v₁ i) + (v₀ i - v₁ i) * (v₀ i - v₁ i) =
      2 * (v₀ i * v₀ i) + 2 * (v₁ i * v₁ i) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub,
        Int.mul_comm (v₁ i) (v₀ i), Int.two_mul, Int.two_mul]
    omega
  rw [hpt]

/-- Cauchy–Schwarz inequality in `ℤ^d`: `⟨u, v⟩² ≤ ‖u‖² * ‖v‖²`. -/
theorem cauchy_schwarz {d : Nat} (u v : Fin d → Int) :
    dot u v * dot u v ≤ normSq u * normSq v := by
  let A := normSq u
  let B := normSq v
  let C := dot u v
  have hA : 0 ≤ A := finSum_nonneg _ (fun i => int_sq_nonneg (u i))
  by_cases hA0 : A = 0
  · have hu0 : ∀ i : Fin d, u i = 0 := by
      have aux : ∀ (l : List (Fin d)), l.foldl (fun acc i => acc + u i * u i) 0 = 0 →
          ∀ i ∈ l, u i = 0 := by
        intro l; induction l with
        | nil => intro _ _ h; cases h
        | cons x xs ih =>
          intro h0 i hi
          simp only [List.foldl_cons, Int.zero_add] at h0
          rw [foldl_int_shift xs (fun y => u y * u y)] at h0
          have hx_nn : 0 ≤ u x * u x := int_sq_nonneg (u x)
          have hxs_nn : 0 ≤ xs.foldl (fun acc y => acc + u y * u y) 0 := by
            have aux2 : ∀ (m : List (Fin d)) (a : Int), 0 ≤ a →
                0 ≤ m.foldl (fun acc y => acc + u y * u y) a := by
              intro m; induction m with
              | nil => intro _ ha; exact ha
              | cons y ys ihy =>
                intro a ha; simp only [List.foldl_cons]
                exact ihy _ (by have := int_sq_nonneg (u y); omega)
            exact aux2 xs 0 (Int.le_refl 0)
          have hux0 : u x * u x = 0 := by omega
          have hxs0 : xs.foldl (fun acc y => acc + u y * u y) 0 = 0 := by omega
          rcases List.mem_cons.mp hi with rfl | hrest
          · exact (Int.mul_eq_zero.mp hux0).elim id id
          · exact ih hxs0 i hrest
      intro i; exact aux (List.finRange d) hA0 i (List.mem_finRange i)
    have hC0 : C = 0 := by
      show (List.finRange d).foldl (fun acc i => acc + u i * v i) 0 = 0
      have h0 : ∀ (l : List (Fin d)), l.foldl (fun acc i => acc + u i * v i) 0 = 0 := by
        intro l; induction l with
        | nil => rfl
        | cons x xs ih => simp [hu0 x, Int.zero_mul, ih]
      exact h0 _
    show C * C ≤ A * B; rw [hC0, hA0]; simp
  · have hApos : 0 < A := by omega
    have hsq : 0 ≤ (List.finRange d).foldl (fun acc i => acc + (A * v i - C * u i) * (A * v i - C * u i)) 0 :=
      finSum_nonneg _ (fun i => int_sq_nonneg _)
    have hexp : (List.finRange d).foldl (fun acc i => acc + (A * v i - C * u i) * (A * v i - C * u i)) 0 =
        A * (A * B - C * C) := by
      have hpt : ∀ i : Fin d, (A * v i - C * u i) * (A * v i - C * u i) =
          (A * A) * (v i * v i) + ((-(2 * A * C)) * (u i * v i) + (C * C) * (u i * u i)) := by
        intro i
        have h1 : (A * v i - C * u i) * (A * v i - C * u i) =
            A * v i * (A * v i) - A * v i * (C * u i) - C * u i * (A * v i) + C * u i * (C * u i) := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_sub]; omega
        have t1 : A * v i * (A * v i) = A * A * (v i * v i) := by
          rw [Int.mul_assoc, Int.mul_left_comm (v i) A (v i), ← Int.mul_assoc]
        have t2 : C * u i * (C * u i) = C * C * (u i * u i) := by
          rw [Int.mul_assoc, Int.mul_left_comm (u i) C (u i), ← Int.mul_assoc]
        have t3 : A * v i * (C * u i) = A * C * (u i * v i) := by
          rw [Int.mul_assoc, Int.mul_left_comm (v i) C (u i), Int.mul_comm (v i) (u i), ← Int.mul_assoc]
        have t4 : C * u i * (A * v i) = A * C * (u i * v i) := by
          rw [Int.mul_assoc, Int.mul_left_comm (u i) A (v i), ← Int.mul_assoc, Int.mul_comm C A]
        have t5 : 2 * A * C * (u i * v i) = A * C * (u i * v i) + A * C * (u i * v i) := by
          rw [Int.mul_assoc 2 A C, Int.two_mul, Int.add_mul]
        rw [h1, t1, t2, t3, t4, Int.neg_mul, t5]; omega
      rw [show (fun acc i => acc + (A * v i - C * u i) * (A * v i - C * u i)) =
          (fun acc i => acc + ((A * A) * (v i * v i) + ((-(2 * A * C)) * (u i * v i) + (C * C) * (u i * u i)))) from
          by funext acc i; rw [hpt i]]
      rw [finSum_add, finSum_add, finSum_mul_const, finSum_mul_const, finSum_mul_const]
      change A * A * B + (-(2 * A * C) * C + C * C * A) = A * (A * B - C * C)
      rw [Int.neg_mul, Int.mul_sub, Int.mul_assoc A A B]
      have h1 : 2 * A * C * C = A * (C * C) + A * (C * C) := by
        rw [Int.mul_assoc 2 A C, Int.mul_assoc 2 (A * C) C, Int.two_mul, Int.mul_assoc A C C]
      have h2 : C * C * A = A * (C * C) := Int.mul_comm (C * C) A
      rw [h1, h2]; omega
    rw [hexp] at hsq
    show C * C ≤ A * B
    apply Classical.byContradiction
    intro hgt
    have hlt : A * B - C * C < 0 := by omega
    have hneg := Int.mul_neg_of_pos_of_neg hApos hlt
    omega

/-- **Tsirelson's `2√2` Quantum CHSH Bound (Tsirelson 1980)**:
    For any quantum observables represented by vectors `u₀, u₁, v₀, v₁ : Fin d → Int`
    with `‖u₀‖² = ‖u₁‖² = N_A` and `‖v₀‖² = ‖v₁‖² = N_B`, the CHSH quantum correlation
    `S = ⟨u₀, v₀⟩ + ⟨u₀, v₁⟩ + ⟨u₁, v₀⟩ - ⟨u₁, v₁⟩` satisfies
      `S² ≤ 8 * N_A * N_B`   (equivalently `|S| / √(N_A N_B) ≤ 2√2`). -/
theorem tsirelson_quantum_bound {d : Nat} (u₀ u₁ v₀ v₁ : Fin d → Int) (N_A N_B : Int)
    (hu₀ : normSq u₀ = N_A) (hu₁ : normSq u₁ = N_A)
    (hv₀ : normSq v₀ = N_B) (hv₁ : normSq v₁ = N_B) :
    let S := dot u₀ v₀ + dot u₀ v₁ + dot u₁ v₀ - dot u₁ v₁
    S * S ≤ 8 * N_A * N_B := by
  let a := dot u₀ (fun i => v₀ i + v₁ i)
  let b := dot u₁ (fun i => v₀ i - v₁ i)
  have hS : dot u₀ v₀ + dot u₀ v₁ + dot u₁ v₀ - dot u₁ v₁ = a + b := by
    show dot u₀ v₀ + dot u₀ v₁ + dot u₁ v₀ - dot u₁ v₁ =
      dot u₀ (fun i => v₀ i + v₁ i) + dot u₁ (fun i => v₀ i - v₁ i)
    rw [dot_add_right, dot_sub_right]; omega
  rw [hS]
  have hab : (a + b) * (a + b) ≤ 2 * (a * a) + 2 * (b * b) := by
    have hdiff : 0 ≤ (a - b) * (a - b) := int_sq_nonneg (a - b)
    have hexp1 : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a, Int.two_mul]; omega
    have hexp2 : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a, Int.two_mul]; omega
    rw [hexp1]; rw [hexp2] at hdiff; omega
  have hcs1 : a * a ≤ N_A * normSq (fun i => v₀ i + v₁ i) := by
    rw [← hu₀]; exact cauchy_schwarz u₀ (fun i => v₀ i + v₁ i)
  have hcs2 : b * b ≤ N_A * normSq (fun i => v₀ i - v₁ i) := by
    rw [← hu₁]; exact cauchy_schwarz u₁ (fun i => v₀ i - v₁ i)
  have hpara := parallelogram_law v₀ v₁
  rw [hv₀, hv₁] at hpara
  have hsum : 2 * (a * a) + 2 * (b * b) ≤ 2 * (N_A * (2 * N_B + 2 * N_B)) := by
    have h1 : 2 * (a * a) + 2 * (b * b) ≤
        2 * (N_A * normSq (fun i => v₀ i + v₁ i)) + 2 * (N_A * normSq (fun i => v₀ i - v₁ i)) := by
      omega
    have h2 : 2 * (N_A * normSq (fun i => v₀ i + v₁ i)) + 2 * (N_A * normSq (fun i => v₀ i - v₁ i)) =
        2 * (N_A * (normSq (fun i => v₀ i + v₁ i) + normSq (fun i => v₀ i - v₁ i))) := by
      rw [Int.mul_add N_A, Int.mul_add 2]
    rw [h2, hpara] at h1
    exact h1
  have hrhs : 2 * (N_A * (2 * N_B + 2 * N_B)) = 8 * N_A * N_B := by
    have h4 : 2 * N_B + 2 * N_B = 4 * N_B := by omega
    rw [h4, Int.mul_left_comm N_A 4 N_B, ← Int.mul_assoc 2 4 (N_A * N_B)]
    rw [← Int.mul_assoc (2 * 4) N_A N_B]
    rfl
  rw [hrhs] at hsum
  exact Int.le_trans hab hsum

/-- **Tightness of Tsirelson's Bound (Quantum Violation Witness)**:
    In `ℤ²`, `u₀ = (1, 0), u₁ = (0, 1), v₀ = (1, 1), v₁ = (1, -1)` satisfy
    `N_A = 1`, `N_B = 2`, and achieve `S = 4`, attaining exact equality
    `S² = 16 = 8 * N_A * N_B` (strictly exceeding the classical limit `4 * N_A * N_B = 8`). -/
theorem tsirelson_tight_witness :
    let u₀ : Fin 2 → Int := fun i => if i.val = 0 then 1 else 0
    let u₁ : Fin 2 → Int := fun i => if i.val = 0 then 0 else 1
    let v₀ : Fin 2 → Int := fun _ => 1
    let v₁ : Fin 2 → Int := fun i => if i.val = 0 then 1 else -1
    let S := dot u₀ v₀ + dot u₀ v₁ + dot u₁ v₀ - dot u₁ v₁
    normSq u₀ = 1 ∧ normSq u₁ = 1 ∧ normSq v₀ = 2 ∧ normSq v₁ = 2 ∧
    S * S = 8 * normSq u₀ * normSq v₀ ∧
    4 * normSq u₀ * normSq v₀ < S * S := by
  decide

#print axioms chsh_deterministic_bound
#print axioms chsh_lhv_bound
#print axioms tsirelson_quantum_bound
#print axioms tsirelson_tight_witness

end ComplexityTheory.CHSHTsirelson
