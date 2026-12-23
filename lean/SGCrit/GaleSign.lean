import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Signs of a real polynomial away from its roots

For a nonzero real polynomial `p` there is a constant `c ≠ 0` such that `c · p(x) · (-1)^{N(x)} > 0` at every `x`
that is not a root, where `N(x)` is the number of roots greater than `x`, counted with multiplicity (`sign_formula`).
This is the input of Gale's lemma ([ST20, Lemma 18]) in `SGCrit/Gale.lean`.
-/

open Polynomial

namespace SGCrit

/-- The number of roots of `p`, counted with multiplicity, that are greater than `x`. -/
noncomputable def nAbove (p : ℝ[X]) (x : ℝ) : ℕ :=
  Multiset.card (p.roots.filter (fun r => x < r))

/-- The sign of `∏_{r ∈ s} (x - r)` for `x ∉ s` is `(-1)^{#{r ∈ s : x < r}}`. -/
theorem prod_sub_sign (s : Multiset ℝ) (x : ℝ) (hx : x ∉ s) :
    0 < (s.map (fun r => x - r)).prod * (-1 : ℝ) ^ Multiset.card (s.filter (fun r => x < r)) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hxa : x ≠ a := fun h => hx (Multiset.mem_cons.2 (Or.inl h))
    have hxs : x ∉ s := fun h => hx (Multiset.mem_cons.2 (Or.inr h))
    have ih' := ih hxs
    rw [Multiset.map_cons, Multiset.prod_cons]
    rcases lt_or_gt_of_ne hxa with h | h
    · rw [Multiset.filter_cons_of_pos (p := fun r => x < r) _ h, Multiset.card_cons, pow_succ]
      have ha : 0 < a - x := by linarith
      have h2 := mul_pos ha ih'
      calc (0 : ℝ) < (a - x) * ((s.map (fun r => x - r)).prod *
            (-1 : ℝ) ^ Multiset.card (s.filter (fun r => x < r))) := h2
        _ = (x - a) * (s.map (fun r => x - r)).prod *
            ((-1 : ℝ) ^ Multiset.card (s.filter (fun r => x < r)) * (-1)) := by ring
    · rw [Multiset.filter_cons_of_neg (p := fun r => x < r) _ (not_lt.2 h.le)]
      have ha : 0 < x - a := by linarith
      have h2 := mul_pos ha ih'
      calc (0 : ℝ) < (x - a) * ((s.map (fun r => x - r)).prod *
            (-1 : ℝ) ^ Multiset.card (s.filter (fun r => x < r))) := h2
        _ = (x - a) * (s.map (fun r => x - r)).prod *
            (-1 : ℝ) ^ Multiset.card (s.filter (fun r => x < r)) := by ring

/-- The sign formula: for `p ≠ 0` there is `c ≠ 0` with `c · p(x) · (-1)^{N(x)} > 0` whenever `p(x) ≠ 0`. -/
theorem sign_formula (p : ℝ[X]) (hp : p ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ x : ℝ, p.eval x ≠ 0 → 0 < c * p.eval x * (-1 : ℝ) ^ nAbove p x := by
  obtain ⟨q, hq, -, hqr⟩ := exists_prod_multiset_X_sub_C_mul p
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hp hq.symm
  have hnz : ∀ x : ℝ, q.eval x ≠ 0 := by
    intro x hx
    have hmem : x ∈ q.roots := (mem_roots hq0).2 hx
    rw [hqr] at hmem
    exact Multiset.notMem_zero x hmem
  have hcont : Continuous fun x : ℝ => q.eval x := q.continuous
  -- `q` has constant sign: compare with `q(0)`
  have hsgn : ∀ x : ℝ, 0 < q.eval 0 * q.eval x := by
    intro x
    by_contra hneg
    have hle : q.eval 0 * q.eval x ≤ 0 := not_lt.1 hneg
    have h0 : (0 : ℝ) ∈ Set.uIcc (q.eval 0) (q.eval x) := by
      rw [Set.mem_uIcc]
      rcases lt_or_gt_of_ne (hnz 0) with h | h
      · left
        constructor
        · exact h.le
        · by_contra hx
          have : q.eval x < 0 := lt_of_not_ge hx
          nlinarith
      · right
        constructor
        · by_contra hx
          have : 0 < q.eval x := lt_of_not_ge hx
          nlinarith
        · exact h.le
    obtain ⟨z, -, hz⟩ := intermediate_value_uIcc hcont.continuousOn h0
    exact hnz z hz
  have hev : ∀ x : ℝ, p.eval x = (p.roots.map (fun r => x - r)).prod * q.eval x := by
    intro x
    have h := congrArg (eval x) hq
    rw [eval_mul, eval_multiset_prod, Multiset.map_map] at h
    rw [← h]
    simp only [Function.comp_def, eval_sub, eval_X, eval_C]
  refine ⟨q.eval 0, hnz 0, fun x hx => ?_⟩
  have hxr : x ∉ p.roots := fun h => hx ((mem_roots hp).1 h)
  have h1 := prod_sub_sign p.roots x hxr
  have h2 := hsgn x
  have h3 := mul_pos h2 h1
  rw [hev x]
  unfold nAbove
  calc (0 : ℝ) < q.eval 0 * q.eval x * ((p.roots.map (fun r => x - r)).prod *
        (-1 : ℝ) ^ Multiset.card (p.roots.filter (fun r => x < r))) := h3
    _ = q.eval 0 * ((p.roots.map (fun r => x - r)).prod * q.eval x) *
        (-1 : ℝ) ^ Multiset.card (p.roots.filter (fun r => x < r)) := by ring

/-- Splitting the elements above `x` at a point `y > x` outside the multiset. -/
theorem card_filter_split (s : Multiset ℝ) (x y : ℝ) (hxy : x < y) (hy : y ∉ s) :
    Multiset.card (s.filter (fun r => x < r)) =
      Multiset.card (s.filter (fun r => x < r ∧ r < y)) + Multiset.card (s.filter (fun r => y < r)) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hya : a ≠ y := fun h => hy (Multiset.mem_cons.2 (Or.inl h.symm))
    have hys : y ∉ s := fun h => hy (Multiset.mem_cons.2 (Or.inr h))
    have ih' := ih hys
    by_cases h1 : x < a
    · by_cases h2 : a < y
      · rw [Multiset.filter_cons_of_pos (p := fun r => x < r) _ h1,
          Multiset.filter_cons_of_pos (p := fun r => x < r ∧ r < y) _ ⟨h1, h2⟩,
          Multiset.filter_cons_of_neg (p := fun r => y < r) _ (not_lt.2 h2.le)]
        simp only [Multiset.card_cons]
        omega
      · have h3 : y < a := lt_of_le_of_ne (not_lt.1 h2) (Ne.symm hya)
        rw [Multiset.filter_cons_of_pos (p := fun r => x < r) _ h1,
          Multiset.filter_cons_of_neg (p := fun r => x < r ∧ r < y) _ (fun h => h2 h.2),
          Multiset.filter_cons_of_pos (p := fun r => y < r) _ h3]
        simp only [Multiset.card_cons]
        omega
    · have h3 : ¬ y < a := fun h => h1 (hxy.trans h)
      rw [Multiset.filter_cons_of_neg (p := fun r => x < r) _ h1,
        Multiset.filter_cons_of_neg (p := fun r => x < r ∧ r < y) _ (fun h => h1 h.1),
        Multiset.filter_cons_of_neg (p := fun r => y < r) _ h3]
      exact ih'

/-- Splitting a multiset at a point outside it. -/
theorem card_split_at (s : Multiset ℝ) (y : ℝ) (hy : y ∉ s) :
    Multiset.card s = Multiset.card (s.filter (fun r => r < y)) + Multiset.card (s.filter (fun r => y < r)) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hya : a ≠ y := fun h => hy (Multiset.mem_cons.2 (Or.inl h.symm))
    have hys : y ∉ s := fun h => hy (Multiset.mem_cons.2 (Or.inr h))
    have ih' := ih hys
    rcases lt_or_gt_of_ne hya with h | h
    · rw [Multiset.filter_cons_of_pos (p := fun r => r < y) _ h,
        Multiset.filter_cons_of_neg (p := fun r => y < r) _ (not_lt.2 h.le)]
      simp only [Multiset.card_cons]
      omega
    · rw [Multiset.filter_cons_of_neg (p := fun r => r < y) _ (not_lt.2 h.le),
        Multiset.filter_cons_of_pos (p := fun r => y < r) _ h]
      simp only [Multiset.card_cons]
      omega

/-- A finite set of roots satisfying a predicate has at most as many elements as the roots, counted with
multiplicity, that satisfy it. -/
theorem card_le_roots_filter (p : ℝ[X]) (hp : p ≠ 0) (P : ℝ → Prop) [DecidablePred P] (T : Finset ℝ)
    (hT : ∀ t ∈ T, p.eval t = 0 ∧ P t) : T.card ≤ Multiset.card (p.roots.filter P) := by
  have hsub : T ⊆ (p.roots.filter P).toFinset := by
    intro t ht
    rw [Multiset.mem_toFinset, Multiset.mem_filter]
    exact ⟨(mem_roots hp).2 (hT t ht).1, (hT t ht).2⟩
  exact (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)

end SGCrit
