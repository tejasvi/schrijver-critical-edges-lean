import SGCrit.Ordered.Zigzag
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

/-!
# The circular chromatic number (Theorem 1.6 of version 7 of the note, second statement)

Let `n` be even, so that `t = n - 2k + 2` is even. A proper colouring with the colours `0, …, t - 1` is a map as in `IsCircular` with
`r = t`. Conversely, let `f` be such a map with some `r`. Two adjacent vertices have values with a difference of at least `1`, so
`v ↦ ⌊f v⌋` is a proper colouring. Let `w 0, …, w (t - 1)` be the vertices of Proposition 10.7 for this colouring. The vertices `w i`
and `w (i + 1)` are adjacent and `f (w i) < f (w (i + 1))`, so `f (w (i + 1)) ≥ f (w i) + 1`. Hence `f (w (t - 1)) - f (w 0) ≥ t - 1`. As
`t - 1` is odd, `w 0` and `w (t - 1)` are adjacent, so this difference is at most `r - 1`, and `r ≥ t` (Corollary 10.8 (2) of the note).
The deduction from Proposition 10.7 is as in the paper of G. Simonyi and G. Tardos (Combinatorica 26 (2006) 587–626).
-/

namespace SGCrit.Ordered

/-- **Theorem 1.6 of the note, second statement** (Corollary 10.8 (2)): if `n` is even, the circular chromatic number of `LG(n,k)` is
`n - 2k + 2`. -/
theorem lg_circular : stmt_lg_circular := by
  intro n k hk hn hev
  constructor
  · -- a proper colouring with `n - 2k + 2` colours
    have hG : ∀ A B, (LG n k).Adj A B → Disjoint A.1 B.1 := by
      rintro A B (h | h)
      · exact h.1
      · exact h.1.symm
    obtain ⟨C⟩ := colorable_of_disjoint hk hn hG
    refine ⟨fun v => ((C v).val : ℝ), fun v => ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (C v).isLt⟩, fun u v huv => ?_⟩
    show 1 ≤ |((C u).val : ℝ) - (C v).val| ∧ |((C u).val : ℝ) - (C v).val| ≤ ((n - 2 * k + 2 : ℕ) : ℝ) - 1
    have hne : (C u).val ≠ (C v).val := fun h => C.valid huv (Fin.ext h)
    have hu' : (C u).val + 1 ≤ n - 2 * k + 2 := (C u).isLt
    have hv' : (C v).val + 1 ≤ n - 2 * k + 2 := (C v).isLt
    have hu : ((C u).val : ℝ) + 1 ≤ ((n - 2 * k + 2 : ℕ) : ℝ) := by exact_mod_cast hu'
    have hv : ((C v).val : ℝ) + 1 ≤ ((n - 2 * k + 2 : ℕ) : ℝ) := by exact_mod_cast hv'
    have hu0 : (0 : ℝ) ≤ (C u).val := Nat.cast_nonneg _
    have hv0 : (0 : ℝ) ≤ (C v).val := Nat.cast_nonneg _
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have h0 : (C u).val + 1 ≤ (C v).val := h
      have h1 : ((C u).val : ℝ) + 1 ≤ (C v).val := by exact_mod_cast h0
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      constructor <;> linarith
    · have h0 : (C v).val + 1 ≤ (C u).val := h
      have h1 : ((C v).val : ℝ) + 1 ≤ (C u).val := by exact_mod_cast h0
      rw [abs_of_nonneg (by linarith)]
      constructor <;> linarith
  · rintro r ⟨f, hf0, hf1⟩
    by_contra hlt
    have hr : r < ((n - 2 * k + 2 : ℕ) : ℝ) := not_le.mp hlt
    obtain ⟨t, ht⟩ : ∃ t, t = n - 2 * k + 2 := ⟨_, rfl⟩
    rw [← ht] at hr
    -- the integral parts are a proper colouring
    have hfl : ∀ v, ((⌊f v⌋₊ : ℕ) : ℝ) ≤ f v := fun v => Nat.floor_le (hf0 v).1
    have hfu : ∀ v, f v < ((⌊f v⌋₊ : ℕ) : ℝ) + 1 := fun v => Nat.lt_floor_add_one (f v)
    have hcp : ∀ A B, (LG n k).Adj A B → ⌊f A⌋₊ ≠ ⌊f B⌋₊ := by
      intro A B hAB he
      have h1 := (hf1 A B hAB).1
      have h2 := hfl A
      have h3 := hfu A
      have h4 := hfl B
      have h5 := hfu B
      rw [he] at h2 h3
      have h6 : |f A - f B| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
    obtain ⟨w, hw1, hw2⟩ := lg_zigzag n k hk hn (fun v => ⌊f v⌋₊) hcp
    rw [← ht] at hw1 hw2
    have hstep : ∀ i, i + 1 < t → f (w i) + 1 ≤ f (w (i + 1)) := by
      intro i hi
      have h1 : ⌊f (w i)⌋₊ + 1 ≤ ⌊f (w (i + 1))⌋₊ := hw1 i (i + 1) (Nat.lt_succ_self i) hi
      have h2 : ((⌊f (w i)⌋₊ : ℕ) : ℝ) + 1 ≤ ((⌊f (w (i + 1))⌋₊ : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 := hfu (w i)
      have h4 := hfl (w (i + 1))
      have h5 := (hf1 _ _ (hw2 i (i + 1) (by omega) hi (by omega))).1
      rw [abs_sub_comm, abs_of_nonneg (by linarith)] at h5
      linarith
    have hsum : ∀ i, i < t → f (w 0) + (i : ℝ) ≤ f (w i) := by
      intro i
      induction i with
      | zero =>
        intro _
        simp
      | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        have h2 := hstep i hi
        rw [Nat.cast_add, Nat.cast_one]
        linarith
    have hev' : t % 2 = 0 := by
      obtain ⟨m, hm⟩ := hev
      omega
    have h1 := hsum (t - 1) (by omega)
    have h2 := (hf1 _ _ (hw2 0 (t - 1) (by omega) (by omega) (by omega))).2
    rw [Nat.cast_sub (show 1 ≤ t by omega), Nat.cast_one] at h1
    have h4 : f (w (t - 1)) - f (w 0) ≤ |f (w 0) - f (w (t - 1))| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    linarith

/-- **Theorem 1.6 of the note.** -/
theorem thm16 : stmt_thm16 := ⟨lg_chromatic, lg_circular⟩

end SGCrit.Ordered
