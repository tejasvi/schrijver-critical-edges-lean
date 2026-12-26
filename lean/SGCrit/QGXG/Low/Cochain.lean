import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Functions on lists modulo 2: boundary and prism

Tools for the lower bound `χ(XG(n,k)) ≥ n - 2k + 2` (`SGCrit.QGXG.Low.Bound`). A simplex is a pair `(a, b)` of lists, the
black and the white vertices. Instead of formal sums of simplices, this part of the library uses functions `F` on simplices
with values in `ℤ/2`; the operations on sums become operations on functions.

* `dl l F`: the sum of `F` over the lists that arise from `l` by leaving out one entry; `dd F`: the same for pairs (the
  boundary).
* `pl φ l F`: the sum of `F` over the lists `a_1, …, a_j, φ(a_j), …, φ(a_r)` for `l = a_1, …, a_r` (the prism of the map
  `φ`); `pp φ ψ F`: first the prism of `φ` on the black entries, then, after applying `φ` to them, the prism of `ψ` on the
  white ones.
* `pl_homotopy`, `pp_dd`: the boundary of the prism consists of the simplex, its image, and the prism of the boundary.
* `Deg l`: two equal adjacent entries; `Nd2 F`: `F` vanishes on pairs with such a list. `pl_deg`: the prism of `φ` gives `0`
  for functions `F ∘ σ` with `σ ∘ φ = σ`.
-/

namespace SGCrit.QGXG.Low

variable {α β M : Type*}

/-! ### Sums over the lists with one entry left out, and over the prism -/

section Sums

variable [AddCommMonoid M]

/-- The sum of `F` over the lists that arise from `l` by leaving out one entry. -/
def dl : List α → (List α → M) → M
  | [], _ => 0
  | a :: l, F => F l + dl l (fun t => F (a :: t))

/-- The prism of `φ`: the sum of `F` over the lists `a_1, …, a_j, φ(a_j), …, φ(a_r)`, for `l = a_1, …, a_r`. -/
def pl (φ : α → α) : List α → (List α → M) → M
  | [], _ => 0
  | a :: l, F => F (a :: φ a :: l.map φ) + pl φ l (fun t => F (a :: t))

theorem dl_add (l : List α) (F G : List α → M) : dl l (fun t => F t + G t) = dl l F + dl l G := by
  induction l generalizing F G with
  | nil => simp only [dl, add_zero]
  | cons a l ih =>
    simp only [dl]
    rw [ih (fun t => F (a :: t)) (fun t => G (a :: t))]
    exact add_add_add_comm _ _ _ _

theorem dl_zero (l : List α) : dl l (fun _ => (0 : M)) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [dl, ih, add_zero]

theorem dl_map (φ : α → β) (l : List α) (F : List β → M) : dl (l.map φ) F = dl l (fun t => F (t.map φ)) := by
  induction l generalizing F with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, dl]
    rw [ih (fun t => F (φ a :: t))]

theorem pl_add (φ : α → α) (l : List α) (F G : List α → M) : pl φ l (fun t => F t + G t) = pl φ l F + pl φ l G := by
  induction l generalizing F G with
  | nil => simp only [pl, add_zero]
  | cons a l ih =>
    simp only [pl]
    rw [ih (fun t => F (a :: t)) (fun t => G (a :: t))]
    exact add_add_add_comm _ _ _ _

/-- The lists of the prism of `φ` over `l` have one entry more than `l`, and their entries are entries of `l` or images of
entries of `l`. -/
theorem pl_eq_zero {φ : α → α} {l : List α} {F : List α → M}
    (h : ∀ t : List α, t.length = l.length + 1 → (∀ x ∈ t, x ∈ l ∨ ∃ y ∈ l, x = φ y) → F t = 0) : pl φ l F = 0 := by
  induction l generalizing F with
  | nil => rfl
  | cons a l ih =>
    have h1 : F (a :: φ a :: l.map φ) = 0 := by
      apply h
      · simp only [List.length_cons, List.length_map]
      · intro x hx
        rcases List.mem_cons.mp hx with h2 | hx
        · exact Or.inl (List.mem_cons.mpr (Or.inl h2))
        · rcases List.mem_cons.mp hx with h2 | hx
          · exact Or.inr ⟨a, List.mem_cons_self, h2⟩
          · obtain ⟨y, hy, h2⟩ := List.mem_map.mp hx
            exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, h2.symm⟩
    have h2 : pl φ l (fun t => F (a :: t)) = 0 := by
      apply ih
      intro t ht hx
      apply h
      · rw [List.length_cons, ht, List.length_cons]
      · intro x hx'
        rcases List.mem_cons.mp hx' with h3 | hx'
        · exact Or.inl (List.mem_cons.mpr (Or.inl h3))
        · rcases hx x hx' with h3 | ⟨y, hy, h3⟩
          · exact Or.inl (List.mem_cons_of_mem _ h3)
          · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, h3⟩
    simp only [pl]
    rw [h1, h2, add_zero]

theorem pl_dl_comm (φ : α → α) (a : List α) (b : List β) (F : List α → List β → M) :
    pl φ a (fun t => dl b (F t)) = dl b (fun s => pl φ a (fun t => F t s)) := by
  induction a generalizing F with
  | nil => simp only [pl, dl_zero]
  | cons x l ih =>
    simp only [pl]
    rw [ih (fun t => F (x :: t)), ← dl_add]

end Sums

/-! ### The prism formula modulo 2 -/

theorem z2 (x : ZMod 2) : x + x = 0 := by
  revert x
  decide

theorem two_z : (2 : ZMod 2) = 0 := by decide

theorem z2_eq {x y : ZMod 2} (h : x + y = 0) : x = y := by
  revert x y
  decide

/-- The prism formula for one list. -/
theorem pl_homotopy (φ : α → α) (l : List α) (F : List α → ZMod 2) :
    pl φ l (fun t => dl t F) + dl l (fun t => pl φ t F) = F l + F (l.map φ) := by
  induction l generalizing F with
  | nil =>
    simp only [pl, dl, List.map_nil, add_zero]
    exact (z2 (F [])).symm
  | cons a l ih =>
    have e1 : pl φ (a :: l) (fun t => dl t F) =
        F (φ a :: l.map φ) + (F (a :: l.map φ) + dl l (fun t => F (a :: φ a :: t.map φ))) +
          (pl φ l F + pl φ l (fun t => dl t (fun s => F (a :: s)))) := by
      rw [← pl_add, ← dl_map φ l (fun t => F (a :: φ a :: t))]
      rfl
    have e2 : dl (a :: l) (fun t => pl φ t F) =
        pl φ l F + (dl l (fun t => F (a :: φ a :: t.map φ)) + dl l (fun t => pl φ t (fun s => F (a :: s)))) := by
      rw [← dl_add]
      rfl
    have e3 := ih (fun s => F (a :: s))
    rw [e1, e2, List.map_cons]
    linear_combination e3 + (F (a :: l.map φ) + dl l (fun t => F (a :: φ a :: t.map φ)) + pl φ l F) * two_z

/-! ### Lists with two equal adjacent entries -/

/-- `l` has two equal adjacent entries. -/
def Deg (l : List α) : Prop := ∃ u x v, l = u ++ x :: x :: v

theorem Deg.map (φ : α → β) {l : List α} (h : Deg l) : Deg (l.map φ) := by
  obtain ⟨u, x, v, rfl⟩ := h
  exact ⟨u.map φ, φ x, v.map φ, by simp only [List.map_append, List.map_cons]⟩

theorem Deg.cons (a : α) {l : List α} (h : Deg l) : Deg (a :: l) := by
  obtain ⟨u, x, v, rfl⟩ := h
  exact ⟨a :: u, x, v, rfl⟩

theorem pl_nd (φ : α → α) (l : List α) (F : List α → ZMod 2) (hF : ∀ t, Deg t → F t = 0) (hl : Deg l) : pl φ l F = 0 := by
  obtain ⟨u, x, v, rfl⟩ := hl
  induction u generalizing F with
  | nil =>
    simp only [List.nil_append, pl, List.map_cons]
    rw [hF (x :: φ x :: φ x :: v.map φ) ⟨[x], φ x, v.map φ, rfl⟩, hF (x :: x :: φ x :: v.map φ) ⟨[], x, φ x :: v.map φ, rfl⟩,
      pl_eq_zero (fun t _ _ => hF (x :: x :: t) ⟨[], x, t, rfl⟩), add_zero, add_zero]
  | cons a u ih =>
    simp only [List.cons_append, pl]
    rw [ih (fun t => F (a :: t)) (fun t ht => hF _ (ht.cons a)), add_zero]
    refine hF _ (Deg.cons a (Deg.cons (φ a) (Deg.map φ ⟨u, x, v, rfl⟩)))

/-- If `σ(φ(x)) = σ(x)` for the entries `x` of `l`, the lists of the prism of `φ` over `l` are mapped by `σ` to lists with two
equal adjacent entries. -/
theorem pl_deg {φ : α → α} {σ : α → β} {l : List α} (h : ∀ x ∈ l, σ (φ x) = σ x) (F : List β → ZMod 2)
    (hF : ∀ t, Deg t → F t = 0) : pl φ l (fun t => F (t.map σ)) = 0 := by
  induction l generalizing F with
  | nil => rfl
  | cons a l ih =>
    have h1 : F ((a :: φ a :: l.map φ).map σ) = 0 := by
      apply hF
      simp only [List.map_cons]
      rw [h a List.mem_cons_self]
      exact ⟨[], σ a, _, rfl⟩
    have h2 : pl φ l (fun t => F ((a :: t).map σ)) = 0 := by
      simp only [List.map_cons]
      exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) (fun s => F (σ a :: s)) (fun t ht => hF _ (ht.cons _))
    simp only [pl]
    rw [h1, h2, add_zero]

/-! ### Pairs of lists -/

/-- Functions on pairs of lists (black entries, white entries) with values in `ℤ/2`. -/
abbrev Fn (α : Type*) : Type _ := List α → List α → ZMod 2

/-- The boundary: the sum over the pairs with one entry left out. -/
def dd (F : Fn α) : Fn α := fun a b => dl a (fun t => F t b) + dl b (fun t => F a t)

/-- The exchange of the two colours. -/
def sw (F : Fn α) : Fn α := fun a b => F b a

/-- The prism of `φ` on the black entries, followed by the prism of `ψ` on the white entries. -/
def pp (φ ψ : α → α) (F : Fn α) : Fn α :=
  fun a b => pl φ a (fun t => F t b) + pl ψ b (fun t => F (a.map φ) t)

/-- `F` at the image of a pair, for maps on the black and on the white entries. -/
def pb (φ ψ : α → α) (F : Fn α) : Fn α := fun a b => F (a.map φ) (b.map ψ)

/-- `F` vanishes on the pairs in which one of the lists has two equal adjacent entries. -/
def Nd2 (F : Fn α) : Prop := (∀ a b, Deg a → F a b = 0) ∧ ∀ a b, Deg b → F a b = 0

theorem Nd2.sw {F : Fn α} (h : Nd2 F) : Nd2 (sw F) := ⟨fun a b ha => h.2 b a ha, fun a b hb => h.1 b a hb⟩

theorem Nd2.pp (φ ψ : α → α) {F : Fn α} (h : Nd2 F) : Nd2 (pp φ ψ F) := by
  refine ⟨fun a b ha => ?_, fun a b hb => ?_⟩
  · show pl φ a (fun t => F t b) + pl ψ b (fun t => F (a.map φ) t) = 0
    rw [pl_nd φ a _ (fun t ht => h.1 t b ht) ha, pl_eq_zero (fun t _ _ => h.1 _ t (ha.map φ)), add_zero]
  · show pl φ a (fun t => F t b) + pl ψ b (fun t => F (a.map φ) t) = 0
    rw [pl_nd ψ b _ (fun t ht => h.2 _ t ht) hb, pl_eq_zero (fun t _ _ => h.2 t b hb), add_zero]

theorem sw_dd (F : Fn α) : sw (dd F) = dd (sw F) := by
  funext a b
  exact add_comm _ _

theorem pp_add (φ ψ : α → α) (F G : Fn α) :
    pp φ ψ (fun a b => F a b + G a b) = fun a b => pp φ ψ F a b + pp φ ψ G a b := by
  funext a b
  show pl φ a (fun t => F t b + G t b) + pl ψ b (fun t => F (a.map φ) t + G (a.map φ) t) =
    (pl φ a (fun t => F t b) + pl ψ b (fun t => F (a.map φ) t)) + (pl φ a (fun t => G t b) + pl ψ b (fun t => G (a.map φ) t))
  rw [pl_add φ a (fun t => F t b) (fun t => G t b), pl_add ψ b (fun t => F (a.map φ) t) (fun t => G (a.map φ) t)]
  exact add_add_add_comm _ _ _ _

/-- The prism formula for pairs. -/
theorem pp_dd (φ ψ : α → α) (F : Fn α) (a b : List α) :
    pp φ ψ (dd F) a b = dd (pp φ ψ F) a b + F a b + pb φ ψ F a b := by
  have h1 := pl_homotopy φ a (fun t => F t b)
  have h2 := pl_homotopy ψ b (fun t => F (a.map φ) t)
  have e1 : pp φ ψ (dd F) a b =
      (pl φ a (fun t => dl t (fun s => F s b)) + dl b (fun s => pl φ a (fun t => F t s))) +
      (dl a (fun s => pl ψ b (fun t => F (s.map φ) t)) + pl ψ b (fun t => dl t (fun s => F (a.map φ) s))) := by
    have c1 := pl_dl_comm φ a b F
    have c2 := pl_dl_comm ψ b (a.map φ) (fun t s => F s t)
    have c3 := dl_map φ a (fun s => pl ψ b (fun t => F s t))
    rw [← c1, ← c3, ← c2, ← pl_add, ← pl_add]
    rfl
  have e2 : dd (pp φ ψ F) a b =
      (dl a (fun t => pl φ t (fun s => F s b)) + dl a (fun s => pl ψ b (fun t => F (s.map φ) t))) +
      (dl b (fun s => pl φ a (fun t => F t s)) + dl b (fun t => pl ψ t (fun s => F (a.map φ) s))) := by
    rw [← dl_add, ← dl_add]
    rfl
  rw [e1, e2]
  show _ = _ + F a b + F (a.map φ) (b.map ψ)
  linear_combination h1 + h2 + (F (a.map φ) b - dl a (fun t => pl φ t (fun s => F s b)) -
    dl b (fun t => pl ψ t (fun s => F (a.map φ) s))) * two_z

end SGCrit.QGXG.Low
