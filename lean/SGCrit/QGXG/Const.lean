import SGCrit.QGXG.Basic
import Mathlib.Data.Finset.Max

/-!
# Section 9: an invariant for alternators

For a list `P` of control pairs `(c_i, d_i)` with `c_i < d_i` and disjoint `A`, `B` with `|A ∪ B|` even, switching
`(A, B)` along `P` gives an interlacing pair if and only if the parity of

  `F(z) = [z ∈ A] + |{i : d_i ≤ z}| + |{i : z ≤ c_i}| + |{s ∈ A ∪ B : s ≤ z}|`

is the same for all `z ∈ A ∪ B` (`altOK_iff_const`). Indeed `|{i : d_i ≤ z}| + |{i : z ≤ c_i}|` is the number of
intervals `[d_i, c_i]` that contain `z`, and the rank of an element of `S = A ∪ B` changes by one from an element to
the next, and by `|S| - 1` (an odd number) across the gap through `n` and `1`. The closure lemmas of Section 9 are
proved with this invariant.
-/

namespace SGCrit.QGXG

/-- `1` if `z ∈ A`, else `0`. -/
def ind (A : Finset ℕ) (z : ℕ) : ℕ := if z ∈ A then 1 else 0

/-- The rank of `z` in `S`: the number of elements of `S` that are at most `z`. -/
def rk (S : Finset ℕ) (z : ℕ) : ℕ := (S.filter (fun s => s ≤ z)).card

/-- The number of pairs of `P` with `d_i ≤ z`. -/
def cD (P : List (ℕ × ℕ)) (z : ℕ) : ℕ := P.countP (fun p => decide (p.2 ≤ z))

/-- The number of pairs of `P` with `z ≤ c_i`. -/
def cC (P : List (ℕ × ℕ)) (z : ℕ) : ℕ := P.countP (fun p => decide (z ≤ p.1))

/-- The invariant `F(z) = [z ∈ A] + |{i : d_i ≤ z}| + |{i : z ≤ c_i}| + (rank of z in A ∪ B)`. -/
def F (A B : Finset ℕ) (P : List (ℕ × ℕ)) (z : ℕ) : ℕ := ind A z + cD P z + cC P z + rk (A ∪ B) z

theorem cnt_eq {P : List (ℕ × ℕ)} (hP : ∀ p ∈ P, p.1 < p.2) (z : ℕ) : cnt P z = cD P z + cC P z := by
  induction P with
  | nil => simp [cnt, cD, cC]
  | cons p P ih =>
    have hp := hP p (List.mem_cons.mpr (Or.inl rfl))
    have ih' := ih (fun q hq => hP q (List.mem_cons.mpr (Or.inr hq)))
    simp only [cnt, cD, cC, List.countP_cons, decide_eq_true_eq] at ih' ⊢
    split_ifs with h1 h2 h3 <;> simp only [inDC] at h1 <;> omega

theorem swIn_iff (P : List (ℕ × ℕ)) (A : Finset ℕ) (z : ℕ) : SwIn P A z ↔ (ind A z + cnt P z) % 2 = 1 := by
  unfold SwIn ind
  by_cases h : z ∈ A
  · simp only [h, ite_true, true_iff]
    constructor <;> intro h' <;> omega
  · simp only [h, ite_false, false_iff]
    constructor <;> intro h' <;> omega

/-- Across a gap `x < y` the rank grows by one. -/
theorem rk_gap_lt {S : Finset ℕ} {x y : ℕ} (hy : y ∈ S) (hxy : x < y) (hno : ∀ s ∈ S, ¬ (x < s ∧ s < y)) :
    rk S y = rk S x + 1 := by
  unfold rk
  have h : S.filter (fun s => s ≤ y) = insert y (S.filter (fun s => s ≤ x)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hs, hsy⟩
      by_cases hsx : s ≤ x
      · exact Or.inr ⟨hs, hsx⟩
      · rcases Nat.lt_or_ge s y with h | h
        · exact absurd ⟨by omega, h⟩ (hno s hs)
        · exact Or.inl (by omega)
    · rintro (rfl | ⟨hs, hsx⟩)
      · exact ⟨hy, le_refl _⟩
      · exact ⟨hs, by omega⟩
  rw [h, Finset.card_insert_of_notMem]
  simp only [Finset.mem_filter, not_and, not_le]
  intro _
  exact hxy

theorem rk_max {S : Finset ℕ} {x : ℕ} (hx : ∀ s ∈ S, s ≤ x) : rk S x = S.card := by
  unfold rk
  rw [Finset.filter_true_of_mem hx]

theorem rk_min {S : Finset ℕ} {y : ℕ} (hy : y ∈ S) (hmin : ∀ s ∈ S, y ≤ s) : rk S y = 1 := by
  unfold rk
  have h : S.filter (fun s => s ≤ y) = {y} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hs, hsy⟩
      have := hmin s hs
      omega
    · rintro rfl
      exact ⟨hy, le_refl _⟩
  rw [h, Finset.card_singleton]

/-- **The invariant.** For control pairs with `c_i < d_i` and disjoint `A`, `B` with `|A ∪ B|` even, switching
along `P` gives an interlacing pair if and only if `F A B P` has the same parity at all elements of `A ∪ B`. -/
theorem altOK_iff_const {A B : Finset ℕ} {P : List (ℕ × ℕ)} (hP : ∀ p ∈ P, p.1 < p.2)
    (heven : (A ∪ B).card % 2 = 0) :
    AltOK A B P ↔ ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, F A B P x % 2 = F A B P y % 2 := by
  have hF : ∀ z, F A B P z = ind A z + cnt P z + rk (A ∪ B) z := by
    intro z
    unfold F
    rw [cnt_eq hP]
    omega
  -- across any gap, `F` keeps its parity exactly when the two elements switch to different sets
  have step : ∀ x y, Gap (A ∪ B) x y →
      ((SwIn P A x ↔ ¬ SwIn P A y) ↔ F A B P x % 2 = F A B P y % 2) := by
    intro x y hg
    obtain ⟨hx, hy, hxy⟩ := hg
    have hr : (rk (A ∪ B) x + 1) % 2 = rk (A ∪ B) y % 2 := by
      rcases hxy with ⟨hlt, hno⟩ | ⟨hlt, hall⟩
      · rw [rk_gap_lt hy hlt hno]
      · rw [rk_max (fun s hs => (hall s hs).2), rk_min hy (fun s hs => (hall s hs).1)]
        omega
    rw [swIn_iff, swIn_iff, hF x, hF y]
    constructor
    · intro h
      by_cases h1 : (ind A x + cnt P x) % 2 = 1
      · have h2 := h.mp h1
        omega
      · have h2 : (ind A y + cnt P y) % 2 = 1 := by
          by_contra h2
          exact h1 (h.mpr h2)
        omega
    · intro h
      constructor
      · intro h1 h2
        omega
      · intro h2
        omega
  constructor
  · intro halt
    rcases (A ∪ B).eq_empty_or_nonempty with he | hne
    · intro x hx
      rw [he] at hx
      exact absurd hx (Finset.notMem_empty x)
    · set m := (A ∪ B).min' hne with hm_def
      have hm : m ∈ A ∪ B := Finset.min'_mem _ hne
      have hmin : ∀ s ∈ A ∪ B, m ≤ s := fun s hs => Finset.min'_le _ s hs
      have key : ∀ z, z ∈ A ∪ B → F A B P z % 2 = F A B P m % 2 := by
        intro z
        induction z using Nat.strong_induction_on with
        | _ z ih =>
          intro hz
          by_cases hzm : z = m
          · rw [hzm]
          · have hlt : m < z := lt_of_le_of_ne (hmin z hz) (Ne.symm hzm)
            have hT : ((A ∪ B).filter (fun s => s < z)).Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hm, hlt⟩⟩
            set x := ((A ∪ B).filter (fun s => s < z)).max' hT with hx_def
            have hxT : x ∈ (A ∪ B).filter (fun s => s < z) := Finset.max'_mem _ hT
            rw [Finset.mem_filter] at hxT
            have hgap : Gap (A ∪ B) x z := by
              refine ⟨hxT.1, hz, Or.inl ⟨hxT.2, fun s hs hxs => ?_⟩⟩
              have hsT : s ∈ (A ∪ B).filter (fun s => s < z) := Finset.mem_filter.mpr ⟨hs, hxs.2⟩
              have hsx : s ≤ x := Finset.le_max' _ s hsT
              omega
            rw [← (step x z hgap).mp (halt x z hgap)]
            exact ih x hxT.2 hxT.1
      intro x hx y hy
      rw [key x hx, key y hy]
  · intro hconst x y hg
    exact (step x y hg).mpr (hconst x hg.1 y hg.2.1)

end SGCrit.QGXG
