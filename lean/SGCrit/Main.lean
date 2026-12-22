import SGCrit.Colouring

/-!
# Theorem 1.1

`colouring : stmt_colouring` (with no named input): rotate so that the regular end `V` contains the first position,
take the colouring `f` of Section 3 (`Edge.exists_colouring`), and pull it back along the rotation.

`critical : stmt_critical`: `χ(SG(n,k) - VW) ≤ n - 2k + 1 < χ(SG(n,k))` under the named input
`premise_LS n k`. `critical_of_SchrijverBound` is the same statement under the global named input
`SchrijverBound`.
-/

namespace SGCrit

theorem pmap_subtype_inj {α : Type*} {p : α → Prop} {o o' : Option α} (H : ∀ a ∈ o, p a)
    (H' : ∀ a ∈ o', p a)
    (h : o.pmap (fun c hc => (⟨c, hc⟩ : Subtype p)) H = o'.pmap (fun c hc => (⟨c, hc⟩ : Subtype p)) H') :
    o = o' := by
  cases o <;> cases o' <;> simp_all

/-- Theorem 1.1, colouring part (with no named input). -/
theorem colouring : stmt_colouring := by
  intro n k V W hreg hadj
  obtain ⟨hVW, hdisj⟩ := hadj
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exfalso
      apply hVW
      apply Subtype.ext
      rw [Finset.card_eq_zero.mp (V.2.1.trans h0), Finset.card_eq_zero.mp (W.2.1.trans h0)]
    · exact h0
  obtain ⟨v₀, hv₀⟩ : V.1.Nonempty := Finset.card_pos.mp (by rw [V.2.1]; exact hk)
  have hn : 0 < n := Nat.zero_lt_of_lt v₀.isLt
  have hrot0 : rot (n - v₀.val) v₀ = ⟨0, hn⟩ := by
    apply Fin.ext
    show (v₀.val + (n - v₀.val)) % n = 0
    rw [Nat.add_sub_of_le v₀.isLt.le, Nat.mod_self]
  -- the normalised edge
  obtain ⟨E, hEV, hEW⟩ : ∃ E : Edge n k, E.V = rotSet (n - v₀.val) V.1 ∧
      E.W = rotSet (n - v₀.val) W.1 :=
    ⟨{ V := rotSet (n - v₀.val) V.1
       W := rotSet (n - v₀.val) W.1
       indV := V.2.2.rotSet _
       indW := W.2.2.rotSet _
       cardV := (card_rotSet _ _).trans V.2.1
       cardW := (card_rotSet _ _).trans W.2.1
       disj := disjoint_rotSet.mpr hdisj
       reg := hreg.rotSet _
       npos := hn
       zero_mem := by
         rw [← hrot0]
         exact rot_mem_rotSet.mpr hv₀ }, rfl, rfl⟩
  obtain ⟨col, hcolD, hcol⟩ := E.exists_colouring
  -- the colours: `s` and the elements of `D`
  let D : Finset (Fin n) := Finset.univ \ (E.V ∪ E.W)
  have hD : ∀ U : Finset (Fin n), ∀ c ∈ col U, c ∈ D := by
    intro U c hc
    have hcD := hcolD U c hc
    simp only [D, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and]
    rintro (h | h)
    · exact hcD.1 h
    · exact hcD.2 h
  have hDcard : D.card = n - 2 * k := by
    simp only [D]
    rw [Finset.card_sdiff, Finset.inter_univ, E.card_VW, Finset.card_univ, Fintype.card_fin]
  have hcard : Fintype.card (Option D) = n - 2 * k + 1 := by
    rw [Fintype.card_option, Fintype.card_coe, hDcard]
  rw [← hcard]
  refine (SimpleGraph.Coloring.mk
    (fun U => (col (rotSet (n - v₀.val) U.1)).pmap (fun c hc => (⟨c, hc⟩ : D)) (hD _)) ?_).colorable
  intro U U' hUU'
  rw [SimpleGraph.deleteEdges_adj] at hUU'
  obtain ⟨⟨hne, hd⟩, hnot⟩ := hUU'
  have hnot' : s(U, U') ≠ s(V, W) := fun h => hnot (Set.mem_singleton_iff.mpr h)
  intro h
  have h' := pmap_subtype_inj _ _ h
  refine hcol _ _ (U.2.2.rotSet _) (U'.2.2.rotSet _) ((card_rotSet _ _).trans U.2.1)
    ((card_rotSet _ _).trans U'.2.1) (disjoint_rotSet.mpr hd) ?_ ?_ h'
  · rintro ⟨h1, h2⟩
    rw [hEV] at h1
    rw [hEW] at h2
    have e1 : U = V := Subtype.ext (rotSet_injective _ h1)
    have e2 : U' = W := Subtype.ext (rotSet_injective _ h2)
    exact hnot' (by rw [e1, e2])
  · rintro ⟨h1, h2⟩
    rw [hEW] at h1
    rw [hEV] at h2
    have e1 : U = W := Subtype.ext (rotSet_injective _ h1)
    have e2 : U' = V := Subtype.ext (rotSet_injective _ h2)
    exact hnot' (by rw [e1, e2, Sym2.eq_swap])

/-- Theorem 1.1 relative to the named input `premise_LS n k`. -/
theorem critical : stmt_critical := by
  intro n k hLS V W hreg hadj
  have hcol := colouring n k V W hreg hadj
  unfold IsCriticalEdge
  have h1 : ((SG n k).deleteEdges {s(V, W)}).chromaticNumber ≤ ((n - 2 * k + 1 : ℕ) : ℕ∞) :=
    hcol.chromaticNumber_le
  have h2 : ¬ (SG n k).chromaticNumber ≤ ((n - 2 * k + 1 : ℕ) : ℕ∞) := fun h =>
    hLS (SimpleGraph.chromaticNumber_le_iff_colorable.mp h)
  exact lt_of_le_of_lt h1 (not_le.mp h2)

/-- Theorem 1.1 under the global named input `SchrijverBound`. -/
theorem critical_of_SchrijverBound (hLS : SchrijverBound) (n k : ℕ) (V W : SGVert n k) (hreg : IsRegular V.1)
    (hadj : (SG n k).Adj V W) : IsCriticalEdge (SG n k) s(V, W) := by
  obtain ⟨hVW, hdisj⟩ := hadj
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exfalso
      apply hVW
      apply Subtype.ext
      rw [Finset.card_eq_zero.mp (V.2.1.trans h0), Finset.card_eq_zero.mp (W.2.1.trans h0)]
    · exact h0
  have hkn : 2 * k ≤ n := by
    have h1 := Finset.card_le_univ (V.1 ∪ W.1)
    rw [Finset.card_union_of_disjoint hdisj, V.2.1, W.2.1, Fintype.card_fin] at h1
    omega
  exact critical n k (hLS n k hk hkn) V W hreg ⟨hVW, hdisj⟩

end SGCrit
