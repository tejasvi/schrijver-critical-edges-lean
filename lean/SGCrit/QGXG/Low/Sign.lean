import SGCrit.QGXG.Low.Cochain
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Abel

/-!
# The sign count

Let `c` be a colouring with values in `{0, …, N - 1}`. A black entry `x` of a pair `(a, b)` gets the sign `(-1)^{c(x)}`, a white
one the opposite sign. `sg c N a b` is `1` if the colours of all entries are different and the signs, in the order of the
colours, are `+, -, +, …`; otherwise it is `0`. It is computed with matrices over `ℤ/2`: every colour contributes one factor
(`mj`), the identity if the colour does not occur, a matrix unit that depends on the sign if it occurs once, and `0` if it
occurs more than once; `Pr c N a b` is the product.

* `sg_dd`: if black and white entries have different colours, the sum of `sg` over the pairs with one entry left out is
  `sg a b + sg b a`. This is the counting step in the proof of Ky Fan's combinatorial lemma (Ann. of Math. 56 (1952)). Here it
  follows from the fact that `X ↦ S X + X S`, for the matrix `S = Sw`, is a derivation that sends the two matrix units to `1`.
* `sg_nd`: `sg` vanishes if a list has two equal adjacent entries.
* `sg_zero`: if there are exactly `N` entries and `sg a b = 1`, all entries are black.
-/

namespace SGCrit.QGXG.Low

variable {α : Type*}

/-- `2 × 2` matrices over `ℤ/2`. -/
abbrev Mat : Type := Matrix (Fin 2) (Fin 2) (ZMod 2)

/-- The factor of the sign `+`: from the state "expect `+`" (`0`) to the state "expect `-`" (`1`). -/
def Tp : Mat := !![0, 1; 0, 0]

/-- The factor of the sign `-`. -/
def Tm : Mat := !![0, 0; 1, 0]

/-- The exchange of the two states. -/
def Sw : Mat := !![0, 1; 1, 0]

theorem mat2 (X : Mat) : X + X = 0 := by
  ext i j
  exact z2 (X i j)

/-! ### The factor of one colour -/

/-- The factor of one colour with `a` as list of black and `b` as list of white entries of this colour, for black sign `+`. -/
def mm : List α → List α → Mat
  | [], [] => 1
  | [_], [] => Tp
  | [], [_] => Tm
  | _, _ => 0

theorem mm_two_left (x x' : α) (l b : List α) : mm (x :: x' :: l) b = 0 := by
  cases b <;> rfl

theorem mm_two_right (a : List α) (y y' : α) (l : List α) : mm a (y :: y' :: l) = 0 := by
  rcases a with _ | ⟨x, _ | ⟨x', a⟩⟩ <;> rfl

theorem mm_one_one (x y : α) : mm [x] [y] = 0 := rfl

theorem mm_swap (a b : List α) : mm b a = Sw * mm a b * Sw := by
  rcases a with _ | ⟨x, _ | ⟨x', a⟩⟩
  · rcases b with _ | ⟨y, _ | ⟨y', b⟩⟩
    · show (1 : Mat) = Sw * 1 * Sw
      decide
    · show Tp = Sw * Tm * Sw
      decide
    · rw [mm_two_left, mm_two_right, mul_zero, zero_mul]
  · rcases b with _ | ⟨y, _ | ⟨y', b⟩⟩
    · show Tm = Sw * Tp * Sw
      decide
    · rw [mm_one_one, mm_one_one, mul_zero, zero_mul]
    · rw [mm_two_left, mm_two_right, mul_zero, zero_mul]
  · rw [mm_two_left, mm_two_right, mul_zero, zero_mul]

theorem dl_mm_right (y y' : α) (b : List α) : dl (y :: y' :: b) (fun t => mm ([] : List α) t) = 0 := by
  rcases b with _ | ⟨y'', b⟩
  · show Tm + (Tm + 0) = 0
    rw [add_zero, mat2]
  · show mm [] (y' :: y'' :: b) + (mm [] (y :: y'' :: b) + (mm [] (y :: y' :: b) +
      dl b (fun t => mm [] (y :: y' :: y'' :: t)))) = 0
    have e : (fun t => mm ([] : List α) (y :: y' :: y'' :: t)) = fun _ => (0 : Mat) :=
      funext fun t => mm_two_right [] y y' (y'' :: t)
    rw [mm_two_right, mm_two_right, mm_two_right, e, dl_zero, add_zero, add_zero, add_zero]

theorem dl_mm_left (x x' : α) (a : List α) : dl (x :: x' :: a) (fun t => mm t ([] : List α)) = 0 := by
  rcases a with _ | ⟨x'', a⟩
  · show Tp + (Tp + 0) = 0
    rw [add_zero, mat2]
  · show mm (x' :: x'' :: a) [] + (mm (x :: x'' :: a) [] + (mm (x :: x' :: a) [] +
      dl a (fun t => mm (x :: x' :: x'' :: t) []))) = 0
    have e : (fun t => mm (x :: x' :: x'' :: t) ([] : List α)) = fun _ => (0 : Mat) :=
      funext fun t => mm_two_left x x' (x'' :: t) []
    rw [mm_two_left, mm_two_left, mm_two_left, e, dl_zero, add_zero, add_zero, add_zero]

theorem mm_deriv (a b : List α) (h : a = [] ∨ b = []) :
    dl a (fun t => mm t b) + dl b (fun t => mm a t) = Sw * mm a b + mm a b * Sw := by
  rcases h with rfl | rfl
  · rcases b with _ | ⟨y, _ | ⟨y', b⟩⟩
    · show (0 : Mat) + 0 = Sw * 1 + 1 * Sw
      rw [mul_one, one_mul, mat2 Sw, add_zero]
    · show (0 : Mat) + (1 + 0) = Sw * Tm + Tm * Sw
      decide
    · rw [dl_mm_right, mm_two_right, mul_zero, zero_mul]
      rfl
  · rcases a with _ | ⟨x, _ | ⟨x', a⟩⟩
    · show (0 : Mat) + 0 = Sw * 1 + 1 * Sw
      rw [mul_one, one_mul, mat2 Sw, add_zero]
    · show (1 + 0 : Mat) + 0 = Sw * Tp + Tp * Sw
      decide
    · rw [dl_mm_left, mm_two_left, mul_zero, zero_mul]
      rfl

/-- The factor of the colour `N`; for odd `N` the signs are exchanged. -/
def mj (N : ℕ) (a b : List α) : Mat := if N % 2 = 0 then mm a b else mm b a

theorem mj_deriv (N : ℕ) (a b : List α) (h : a = [] ∨ b = []) :
    dl a (fun t => mj N t b) + dl b (fun t => mj N a t) = Sw * mj N a b + mj N a b * Sw := by
  unfold mj
  by_cases hN : N % 2 = 0
  · simp only [hN, ite_true]
    exact mm_deriv a b h
  · simp only [hN, ite_false]
    rw [add_comm]
    exact mm_deriv b a h.symm

theorem mj_swap (N : ℕ) (a b : List α) : mj N b a = Sw * mj N a b * Sw := by
  unfold mj
  by_cases hN : N % 2 = 0
  · simp only [hN, ite_true]
    exact mm_swap a b
  · simp only [hN, ite_false]
    exact mm_swap b a

theorem mj_two_left (N : ℕ) {a : List α} (b : List α) (h : 2 ≤ a.length) : mj N a b = 0 := by
  rcases a with _ | ⟨x, _ | ⟨x', a⟩⟩
  · simp at h
  · simp at h
  · unfold mj
    rw [mm_two_left, mm_two_right, ite_self]

/-! ### Lists of one colour, and the product over the colours -/

/-- The entries of `l` of colour `N`. -/
def cls (c : α → ℕ) (N : ℕ) (l : List α) : List α := l.filter (fun x => decide (c x = N))

/-- The entries of `l` of another colour than `N`. -/
def rest (c : α → ℕ) (N : ℕ) (l : List α) : List α := l.filter (fun x => !decide (c x = N))

section Lists

variable (c : α → ℕ) (N : ℕ)

theorem cls_cons_eq {x : α} (h : c x = N) (l : List α) : cls c N (x :: l) = x :: cls c N l := by
  simp [cls, h]

theorem cls_cons_ne {x : α} (h : c x ≠ N) (l : List α) : cls c N (x :: l) = cls c N l := by
  simp [cls, h]

theorem rest_cons_eq {x : α} (h : c x = N) (l : List α) : rest c N (x :: l) = rest c N l := by
  simp [rest, h]

theorem rest_cons_ne {x : α} (h : c x ≠ N) (l : List α) : rest c N (x :: l) = x :: rest c N l := by
  simp [rest, h]

theorem mem_cls {x : α} {l : List α} : x ∈ cls c N l ↔ x ∈ l ∧ c x = N := by
  simp [cls]

theorem mem_rest {x : α} {l : List α} : x ∈ rest c N l ↔ x ∈ l ∧ c x ≠ N := by
  simp [rest]

theorem length_split (l : List α) : (rest c N l).length + (cls c N l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases h : c x = N
    · rw [rest_cons_eq c N h, cls_cons_eq c N h, List.length_cons, List.length_cons]
      omega
    · rw [rest_cons_ne c N h, cls_cons_ne c N h, List.length_cons, List.length_cons]
      omega

/-- The product rule for leaving out one entry. -/
theorem dl_split (l : List α) (X Y : List α → Mat) :
    dl l (fun t => X (rest c N t) * Y (cls c N t)) =
      dl (rest c N l) X * Y (cls c N l) + X (rest c N l) * dl (cls c N l) Y := by
  induction l generalizing X Y with
  | nil =>
    show (0 : Mat) = 0 * Y [] + X [] * 0
    rw [zero_mul, mul_zero, add_zero]
  | cons x l ih =>
    by_cases h : c x = N
    · have e := ih X (fun s => Y (x :: s))
      simp only [dl, rest_cons_eq c N h, cls_cons_eq c N h]
      rw [e, mul_add]
      exact add_left_comm _ _ _
    · have e := ih (fun s => X (x :: s)) Y
      simp only [dl, rest_cons_ne c N h, cls_cons_ne c N h]
      rw [e, add_mul, add_assoc]

end Lists

/-- The product of the factors of the colours `0, …, N - 1`. -/
def Pr (c : α → ℕ) : ℕ → List α → List α → Mat
  | 0, _, _ => 1
  | N + 1, a, b => Pr c N (rest c N a) (rest c N b) * mj N (cls c N a) (cls c N b)

theorem Pr_nil (c : α → ℕ) (N : ℕ) : Pr c N [] [] = 1 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    show Pr c N [] [] * mj N [] [] = 1
    rw [ih, one_mul]
    unfold mj
    exact ite_self _

theorem Pr_swap (c : α → ℕ) (N : ℕ) (a b : List α) : Pr c N b a = Sw * Pr c N a b * Sw := by
  induction N generalizing a b with
  | zero =>
    show (1 : Mat) = Sw * 1 * Sw
    decide
  | succ N ih =>
    show Pr c N (rest c N b) (rest c N a) * mj N (cls c N b) (cls c N a) =
      Sw * (Pr c N (rest c N a) (rest c N b) * mj N (cls c N a) (cls c N b)) * Sw
    rw [ih (rest c N a) (rest c N b), mj_swap N (cls c N a) (cls c N b)]
    have e : Sw * Sw = 1 := by decide
    generalize Pr c N (rest c N a) (rest c N b) = X
    generalize mj N (cls c N a) (cls c N b) = Y
    calc Sw * X * Sw * (Sw * Y * Sw) = Sw * X * (Sw * Sw) * Y * Sw := by simp only [mul_assoc]
      _ = Sw * (X * Y) * Sw := by rw [e, mul_one]; simp only [mul_assoc]

/-- Leaving out one entry acts on `Pr` as the derivation `X ↦ S X + X S`. -/
theorem Pr_deriv (c : α → ℕ) (N : ℕ) (a b : List α) (ha : ∀ x ∈ a, c x < N) (hb : ∀ y ∈ b, c y < N)
    (hab : ∀ x ∈ a, ∀ y ∈ b, c x ≠ c y) :
    dl a (fun t => Pr c N t b) + dl b (fun t => Pr c N a t) = Sw * Pr c N a b + Pr c N a b * Sw := by
  induction N generalizing a b with
  | zero =>
    have ea : a = [] := List.eq_nil_iff_forall_not_mem.mpr (fun x hx => Nat.not_lt_zero _ (ha x hx))
    have eb : b = [] := List.eq_nil_iff_forall_not_mem.mpr (fun x hx => Nat.not_lt_zero _ (hb x hx))
    subst ea eb
    show (0 : Mat) + 0 = Sw * 1 + 1 * Sw
    rw [mul_one, one_mul, mat2 Sw, add_zero]
  | succ N ih =>
    have h1 := ih (rest c N a) (rest c N b)
      (fun x hx => by
        have h2 := (mem_rest c N).mp hx
        have h3 := ha x h2.1
        have h4 := h2.2
        omega)
      (fun x hx => by
        have h2 := (mem_rest c N).mp hx
        have h3 := hb x h2.1
        have h4 := h2.2
        omega)
      (fun x hx y hy => hab x ((mem_rest c N).mp hx).1 y ((mem_rest c N).mp hy).1)
    have h2 : cls c N a = [] ∨ cls c N b = [] := by
      by_contra hc
      rw [not_or] at hc
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hc.1
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hc.2
      have h3 := (mem_cls c N).mp hx
      have h4 := (mem_cls c N).mp hy
      exact hab x h3.1 y h4.1 (h3.2.trans h4.2.symm)
    have h3 := mj_deriv N (cls c N a) (cls c N b) h2
    have e1 := dl_split c N a (fun s => Pr c N s (rest c N b)) (fun s => mj N s (cls c N b))
    have e2 := dl_split c N b (fun s => Pr c N (rest c N a) s) (fun s => mj N (cls c N a) s)
    show dl a (fun t => Pr c N (rest c N t) (rest c N b) * mj N (cls c N t) (cls c N b)) +
        dl b (fun t => Pr c N (rest c N a) (rest c N t) * mj N (cls c N a) (cls c N t)) =
      Sw * (Pr c N (rest c N a) (rest c N b) * mj N (cls c N a) (cls c N b)) +
        Pr c N (rest c N a) (rest c N b) * mj N (cls c N a) (cls c N b) * Sw
    rw [e1, e2]
    generalize Pr c N (rest c N a) (rest c N b) = X at h1 ⊢
    generalize mj N (cls c N a) (cls c N b) = Y at h3 ⊢
    generalize dl (rest c N a) (fun s => Pr c N s (rest c N b)) = D1 at h1 ⊢
    generalize dl (rest c N b) (fun s => Pr c N (rest c N a) s) = D2 at h1 ⊢
    generalize dl (cls c N a) (fun s => mj N s (cls c N b)) = D3 at h3 ⊢
    generalize dl (cls c N b) (fun s => mj N (cls c N a) s) = D4 at h3 ⊢
    calc D1 * Y + X * D3 + (D2 * Y + X * D4) = (D1 + D2) * Y + X * (D3 + D4) := by
          rw [add_mul, mul_add]
          exact add_add_add_comm _ _ _ _
      _ = (Sw * (X * Y) + X * Y * Sw) + (X * (Sw * Y) + X * (Sw * Y)) := by
          rw [h1, h3, add_mul, mul_add]
          simp only [mul_assoc]
          abel
      _ = Sw * (X * Y) + X * Y * Sw := by rw [mat2, add_zero]

/-! ### The function `sg` -/

/-- The sum of the first row. -/
def rs (X : Mat) : ZMod 2 := X 0 0 + X 0 1

theorem rs_add (X Y : Mat) : rs (X + Y) = rs X + rs Y := add_add_add_comm _ _ _ _

theorem dl_rs (l : List α) (F : List α → Mat) : dl l (fun t => rs (F t)) = rs (dl l F) := by
  induction l generalizing F with
  | nil =>
    show (0 : ZMod 2) = 0 + 0
    rw [add_zero]
  | cons a l ih =>
    simp only [dl]
    rw [rs_add, ih (fun t => F (a :: t))]

theorem rs_deriv (P : Mat) : rs (Sw * P + P * Sw) = rs P + rs (Sw * P * Sw) := by
  have h1 : ∀ (Q : Mat) (j : Fin 2), (Sw * Q) 0 j = Q 1 j := by
    intro Q j
    simp [Sw, Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : ∀ (Q : Mat) (i : Fin 2), (Q * Sw) i 0 = Q i 1 := by
    intro Q i
    simp [Sw, Matrix.mul_apply, Fin.sum_univ_two]
  have h3 : ∀ (Q : Mat) (i : Fin 2), (Q * Sw) i 1 = Q i 0 := by
    intro Q i
    simp [Sw, Matrix.mul_apply, Fin.sum_univ_two]
  rw [rs_add]
  unfold rs
  rw [h1, h1, h2, h3, h2, h3, h1, h1]
  ring

/-- `1` if the colours of the entries are different and the signs, in the order of the colours, are `+, -, +, …`, and `0`
otherwise (for colours smaller than `N`). -/
def sg (c : α → ℕ) (N : ℕ) : Fn α := fun a b => rs (Pr c N a b)

theorem sg_nil (c : α → ℕ) (N : ℕ) : sg c N [] [] = 1 := by
  show rs (Pr c N [] []) = 1
  rw [Pr_nil]
  decide

/-- The counting step of Fan's lemma. -/
theorem sg_dd {c : α → ℕ} {N : ℕ} (hc : ∀ x, c x < N) {a b : List α} (hab : ∀ x ∈ a, ∀ y ∈ b, c x ≠ c y) :
    dd (sg c N) a b = sg c N a b + sw (sg c N) a b := by
  show dl a (fun t => rs (Pr c N t b)) + dl b (fun t => rs (Pr c N a t)) = rs (Pr c N a b) + rs (Pr c N b a)
  rw [dl_rs, dl_rs, ← rs_add, Pr_deriv c N a b (fun x _ => hc x) (fun x _ => hc x) hab, rs_deriv, ← Pr_swap]

theorem deg_length {l : List α} (h : Deg l) : 2 ≤ l.length := by
  obtain ⟨u, x, v, rfl⟩ := h
  simp only [List.length_append, List.length_cons]
  omega

theorem Pr_deg (c : α → ℕ) (N : ℕ) (u v : List α) (x : α) (b : List α) (hx : c x < N) :
    Pr c N (u ++ x :: x :: v) b = 0 := by
  induction N generalizing u v b with
  | zero => exact absurd hx (Nat.not_lt_zero _)
  | succ N ih =>
    show Pr c N (rest c N (u ++ x :: x :: v)) (rest c N b) * mj N (cls c N (u ++ x :: x :: v)) (cls c N b) = 0
    by_cases h : c x = N
    · have e : cls c N (u ++ x :: x :: v) = cls c N u ++ x :: x :: cls c N v := by
        show List.filter _ _ = List.filter _ _ ++ x :: x :: List.filter _ _
        simp [List.filter_append, h]
      rw [mj_two_left N _ (by rw [e]; exact deg_length ⟨_, x, _, rfl⟩), mul_zero]
    · have e : rest c N (u ++ x :: x :: v) = rest c N u ++ x :: x :: rest c N v := by
        show List.filter _ _ = List.filter _ _ ++ x :: x :: List.filter _ _
        simp [List.filter_append, h]
      rw [e, ih _ _ _ (by omega), zero_mul]

theorem sg_nd {c : α → ℕ} {N : ℕ} (hc : ∀ x, c x < N) : Nd2 (sg c N) := by
  constructor
  · rintro a b ⟨u, x, v, rfl⟩
    show rs (Pr c N _ b) = 0
    rw [Pr_deg c N u v x b (hc x)]
    decide
  · rintro a b ⟨u, x, v, rfl⟩
    show rs (Pr c N a _) = 0
    rw [Pr_swap c N (u ++ x :: x :: v) a, Pr_deg c N u v x a (hc x), mul_zero, zero_mul]
    decide

/-! ### Full simplices -/

theorem mj_length (N : ℕ) {a b : List α} (h : mj N a b ≠ 0) : a.length + b.length ≤ 1 := by
  rcases a with _ | ⟨x, _ | ⟨x', a⟩⟩
  · rcases b with _ | ⟨y, _ | ⟨y', b⟩⟩
    · simp
    · simp
    · exact absurd (by unfold mj; rw [mm_two_left, mm_two_right, ite_self]) h
  · rcases b with _ | ⟨y, b⟩
    · simp
    · refine absurd ?_ h
      unfold mj
      rcases b with _ | ⟨y', b⟩
      · rw [mm_one_one, mm_one_one, ite_self]
      · rw [mm_two_left, mm_two_right, ite_self]
  · exact absurd (mj_two_left N b (by simp only [List.length_cons]; omega)) h

theorem Pr_length (c : α → ℕ) (N : ℕ) (a b : List α) (ha : ∀ x ∈ a, c x < N) (hb : ∀ y ∈ b, c y < N)
    (h : Pr c N a b ≠ 0) : a.length + b.length ≤ N := by
  induction N generalizing a b with
  | zero =>
    have ea : a = [] := List.eq_nil_iff_forall_not_mem.mpr (fun x hx => Nat.not_lt_zero _ (ha x hx))
    have eb : b = [] := List.eq_nil_iff_forall_not_mem.mpr (fun x hx => Nat.not_lt_zero _ (hb x hx))
    subst ea eb
    simp
  | succ N ih =>
    have h1 : Pr c N (rest c N a) (rest c N b) ≠ 0 := fun e => h (by
      show Pr c N (rest c N a) (rest c N b) * _ = 0
      rw [e, zero_mul])
    have h2 : mj N (cls c N a) (cls c N b) ≠ 0 := fun e => h (by
      show _ * mj N (cls c N a) (cls c N b) = 0
      rw [e, mul_zero])
    have h3 := mj_length N h2
    have h4 := ih _ _
      (fun x hx => by
        have h5 := (mem_rest c N).mp hx
        have h6 := ha x h5.1
        have h7 := h5.2
        omega)
      (fun x hx => by
        have h5 := (mem_rest c N).mp hx
        have h6 := hb x h5.1
        have h7 := h5.2
        omega) h1
    have h5 := length_split c N a
    have h6 := length_split c N b
    omega

/-- With as many entries as colours, a product with nonzero first row has only black entries. -/
theorem Pr_row (c : α → ℕ) (N : ℕ) (a b : List α) (ha : ∀ x ∈ a, c x < N) (hb : ∀ y ∈ b, c y < N)
    (hl : a.length + b.length = N) (j : Fin 2) (h : Pr c N a b 0 j ≠ 0) : b = [] ∧ j.val = N % 2 := by
  induction N generalizing a b j with
  | zero =>
    have eb : b = [] := List.eq_nil_iff_forall_not_mem.mpr (fun x hx => Nat.not_lt_zero _ (hb x hx))
    refine ⟨eb, ?_⟩
    change (1 : Mat) 0 j ≠ 0 at h
    revert h
    revert j
    decide
  | succ N ih =>
    change (Pr c N (rest c N a) (rest c N b) * mj N (cls c N a) (cls c N b)) 0 j ≠ 0 at h
    rw [Matrix.mul_apply] at h
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 : Pr c N (rest c N a) (rest c N b) 0 i ≠ 0 := left_ne_zero_of_mul hi
    have h2 : mj N (cls c N a) (cls c N b) i j ≠ 0 := right_ne_zero_of_mul hi
    have ra : ∀ x ∈ rest c N a, c x < N := fun x hx => by
      have h5 := (mem_rest c N).mp hx
      have h6 := ha x h5.1
      have h7 := h5.2
      omega
    have rb : ∀ x ∈ rest c N b, c x < N := fun x hx => by
      have h5 := (mem_rest c N).mp hx
      have h6 := hb x h5.1
      have h7 := h5.2
      omega
    have h3 : (cls c N a).length + (cls c N b).length ≤ 1 := mj_length N (fun e => h2 (by rw [e]; rfl))
    have h4 := Pr_length c N _ _ ra rb (fun e => h1 (by rw [e]; rfl))
    have h5 := length_split c N a
    have h6 := length_split c N b
    obtain ⟨h7, h8⟩ := ih _ _ ra rb (by omega) i h1
    have h9 : (cls c N a).length + (cls c N b).length = 1 := by omega
    have h10 : cls c N b = [] ∧ j.val = (N + 1) % 2 := by
      revert h2 h9
      generalize cls c N a = P
      generalize cls c N b = Q
      intro h2 h9
      rcases P with _ | ⟨x, _ | ⟨x', P⟩⟩
      · rcases Q with _ | ⟨y, _ | ⟨y', Q⟩⟩
        · simp at h9
        · exfalso
          unfold mj at h2
          rcases Nat.mod_two_eq_zero_or_one N with hN | hN
          · rw [ite_eq_left hN] at h2
            have hi0 : i = 0 := Fin.ext (h8.trans hN)
            subst hi0
            change Tm 0 j ≠ 0 at h2
            clear hi h
            revert h2
            revert j
            decide
          · rw [ite_eq_right (by omega)] at h2
            have hi1 : i = 1 := Fin.ext (h8.trans hN)
            subst hi1
            change Tp 1 j ≠ 0 at h2
            clear hi h
            revert h2
            revert j
            decide
        · simp only [List.length_cons, List.length_nil] at h9
          omega
      · rcases Q with _ | ⟨y, Q⟩
        · refine ⟨rfl, ?_⟩
          unfold mj at h2
          rcases Nat.mod_two_eq_zero_or_one N with hN | hN
          · rw [ite_eq_left hN] at h2
            have hi0 : i = 0 := Fin.ext (h8.trans hN)
            subst hi0
            change Tp 0 j ≠ 0 at h2
            have h11 : j.val = 1 := by
              clear hi h
              revert h2
              revert j
              decide
            omega
          · rw [ite_eq_right (by omega)] at h2
            have hi1 : i = 1 := Fin.ext (h8.trans hN)
            subst hi1
            change Tm 1 j ≠ 0 at h2
            have h11 : j.val = 0 := by
              clear hi h
              revert h2
              revert j
              decide
            omega
        · simp only [List.length_cons, List.length_nil] at h9
          omega
      · simp only [List.length_cons] at h9
        omega
    refine ⟨?_, h10.2⟩
    rw [h7, h10.1] at h6
    exact List.eq_nil_of_length_eq_zero h6.symm

/-- If there are as many entries as colours and there is a white entry, then `sg = 0`. -/
theorem sg_zero {c : α → ℕ} {N : ℕ} (hc : ∀ x, c x < N) {a b : List α} (hb : b ≠ []) (hl : a.length + b.length = N) :
    sg c N a b = 0 := by
  have h : ∀ j : Fin 2, Pr c N a b 0 j = 0 := by
    intro j
    by_contra h
    exact hb (Pr_row c N a b (fun x _ => hc x) (fun x _ => hc x) hl j h).1
  show Pr c N a b 0 0 + Pr c N a b 0 1 = 0
  rw [h 0, h 1, add_zero]

end SGCrit.QGXG.Low
