import SGCrit.Ordered.Bound
import Mathlib.Data.Finset.Sort

/-!
# Disjoint sets of the same colour (Corollary 1.7 of version 7 of the note)

`cor17`: for `k, t ≥ 1`, if the `k`-subsets of a set `S` of `t + 2k - 1` elements of a linear order are coloured with `t` colours,
then there are disjoint sets `A` and `B` of the same colour with `A → B`. With `n = t + 2k - 1` the graph `LG(n,k)` has chromatic
number `t + 1`, so the colouring that is carried over from `S` to `{1, …, n}` by the increasing bijection is not proper.
-/

namespace SGCrit.Ordered

open SGCrit.QGXG (Vtx)

/-- A map that is strictly increasing on `A ∪ B` preserves `A → B`. -/
theorem Arrow.image {α β : Type*} [LinearOrder α] [LinearOrder β] {A B : Finset α} {f : α → β}
    (hf : ∀ x y, (x ∈ A ∨ x ∈ B) → (y ∈ A ∨ y ∈ B) → x < y → f x < f y) (h : Arrow A B) : Arrow (A.image f) (B.image f) := by
  obtain ⟨h1, ⟨a, ha, h2⟩, h3⟩ := h
  have hr : ∀ x y, (x ∈ A ∨ x ∈ B) → (y ∈ A ∨ y ∈ B) → f x < f y → x < y := by
    intro x y hx hy hxy
    by_contra hc
    rcases lt_or_eq_of_le (not_lt.mp hc) with h4 | h4
    · exact absurd (hf y x hy hx h4) (not_lt.mpr hxy.le)
    · rw [h4] at hxy
      exact lt_irrefl _ hxy
  refine ⟨?_, ⟨f a, Finset.mem_image_of_mem f ha, ?_⟩, ?_⟩
  · rw [Finset.disjoint_left]
    intro z hzA hzB
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hzA
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hzB
    have hne : x ≠ y := fun e => Finset.disjoint_left.mp h1 hx (e ▸ hy)
    rcases lt_or_gt_of_ne hne with h4 | h4
    · exact absurd (hf x y (Or.inl hx) (Or.inr hy) h4) (by rw [hxy]; exact lt_irrefl _)
    · exact absurd (hf y x (Or.inr hy) (Or.inl hx) h4) (by rw [hxy]; exact lt_irrefl _)
  · intro z hz
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
    exact hf a b (Or.inl ha) (Or.inr hb) (h2 b hb)
  · intro y hy y' hy' hlt hno z hz
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hy'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    refine hf x b (Or.inl hx) (Or.inr hb) (h3 b hb b' hb' (hr b b' (Or.inr hb) (Or.inr hb') hlt) ?_ x hx)
    rintro u hu ⟨h4, h5⟩
    refine hno (f u) (hu.imp (Finset.mem_image_of_mem f) (Finset.mem_image_of_mem f)) ⟨?_, ?_⟩
    · exact hf b u (Or.inr hb) hu h4
    · exact hf u b' hu (Or.inr hb') h5

/-- **Corollary 1.7 of the note.** -/
theorem cor17.{u} : stmt_cor17.{u} := by
  intro α _ S k t hk ht hS c
  obtain ⟨n, hn⟩ : ∃ n, n = t + 2 * k - 1 := ⟨_, rfl⟩
  have hSn : S.card = n := hS.trans hn.symm
  have hn0 : 0 < n := by omega
  -- the increasing bijection from `{1, …, n}` to `S`
  obtain ⟨f, hf⟩ : ∃ f : ℕ → α, ∀ i, f i = S.orderEmbOfFin hSn ⟨(i - 1) % n, Nat.mod_lt _ hn0⟩ := ⟨_, fun _ => rfl⟩
  have hfS : ∀ i, f i ∈ S := fun i => by
    rw [hf]
    exact S.orderEmbOfFin_mem hSn _
  have hfm : ∀ i j, 1 ≤ i → j ≤ n → i < j → f i < f j := by
    intro i j hi hj hij
    rw [hf, hf]
    apply (S.orderEmbOfFin hSn).strictMono
    show (i - 1) % n < (j - 1) % n
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  -- the colouring of `LG(n,k)` is not proper
  have hnot : ¬ (LG n k).Colorable t := by
    have h := lg_not_colorable (n := n) hk (by omega)
    rwa [show n - 2 * k + 1 = t by omega] at h
  have hex : ∃ A B : Vtx n k, (LG n k).Adj A B ∧ c (A.1.image f) = c (B.1.image f) := by
    by_contra hc
    refine hnot ⟨SimpleGraph.Coloring.mk (fun A => c (A.1.image f)) ?_⟩
    intro A B hAB he
    exact hc ⟨A, B, hAB, he⟩
  have hcard : ∀ A : Vtx n k, (A.1.image f).card = k := by
    intro A
    rw [Finset.card_image_of_injOn, A.2.2.1]
    intro x hx y hy hxy
    have h1 := A.2.1 x (Finset.mem_coe.mp hx)
    have h2 := A.2.1 y (Finset.mem_coe.mp hy)
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h3 | h3
    · exact absurd (hfm x y h1.1 h2.2 h3) (by rw [hxy]; exact lt_irrefl _)
    · exact absurd (hfm y x h2.1 h1.2 h3) (by rw [hxy]; exact lt_irrefl _)
  have hsub : ∀ A : Vtx n k, A.1.image f ⊆ S := by
    intro A z hz
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hz
    exact hfS x
  have hmono : ∀ A B : Vtx n k, ∀ x y, (x ∈ A.1 ∨ x ∈ B.1) → (y ∈ A.1 ∨ y ∈ B.1) → x < y → f x < f y := by
    intro A B x y hx hy hxy
    refine hfm x y ?_ ?_ hxy
    · exact hx.elim (fun h => (A.2.1 x h).1) (fun h => (B.2.1 x h).1)
    · exact hy.elim (fun h => (A.2.1 y h).2) (fun h => (B.2.1 y h).2)
  obtain ⟨A, B, hAB, he⟩ := hex
  rcases hAB with h | h
  · have h1 := h.image (hmono A B)
    exact ⟨A.1.image f, B.1.image f, hsub A, hsub B, hcard A, hcard B, h1.1, he, h1⟩
  · have h1 := h.image (hmono B A)
    exact ⟨B.1.image f, A.1.image f, hsub B, hsub A, hcard B, hcard A, h1.1, he.symm, h1⟩

end SGCrit.Ordered
