import SGCrit.SpecF

/-!
# Theorem 1.5 of the note (version 5): `QG(n,k) = XG(n,k)`

Under the recursion of Lemma 9.8 (the named input `KSRec`), every edge of `QG(n,k)` is an edge of `XG(n,k)`
(`qg_le_xg`, from `qg_sub_xg`). `XG(n,k)` has a proper colouring with `n - 2k + 2` colours (`xg_colorable`). If
moreover `χ(QG(n,k)) ≥ n - 2k + 2` ([KS17, Theorem 1]) and every edge of `XG(n,k)` is critical ([KS2, Theorem 1.1]),
then the two graphs are equal (`thm15`): an edge `e` of `XG(n,k)` missing from `QG(n,k)` would give
`n - 2k + 2 ≤ χ(QG(n,k)) ≤ χ(XG(n,k) - e) < χ(XG(n,k)) ≤ n - 2k + 2`. In particular two vertices are adjacent in
`QG(n,k)` exactly when they form an almost-interlacing pair (`qg_adj_iff`), and every edge of `QG(n,k)` is critical
(`qg_critical`). `XG n k` is defined from Section 9 of the note, which identifies its alternators with those of
[KS2, Section 3], and so its almost-interlacing pairs with those of [KS2]. That identification is proved with the
definitions of [KS2] as written there (`SGCrit.QGXG.KS2.almostInter_iff`, `SGCrit.QGXG.xg_eq`), and
`SGCrit.QGXG.thm15_ks2` uses it to prove Theorem 1.5 with the named input [KS2, Theorem 1.1] about the graph of
[KS2]. The statement that `XG(n,k)` is a quadrangulation of `RP^{n-2k}` is not formalized.
-/

namespace SGCrit.QGXG

theorem qg_le_xg : stmt_qg_le_xg := by
  intro EK EB hrec n k hk hn A B hAB
  obtain ⟨hne, h⟩ := hAB
  refine ⟨hne, ?_⟩
  rcases h with h | h
  · exact (qg_sub_xg hrec n k hk hn).1 _ h
  · exact almostInter_symm ((qg_sub_xg hrec n k hk hn).1 _ h)

/-- `XG(n,k)` has a proper colouring with `n - 2k + 2` colours: colour `A` by `max (max A) (2k - 1) - (2k - 1)`; the
sets with `max A ≤ 2k - 1` lie in `[2k - 1]`, so no two of them are disjoint, and two sets with the same larger maximum
meet. -/
theorem xg_colorable {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) : (XG n k).Colorable (n - 2 * k + 2) := by
  have hsup_le : ∀ A : Vtx n k, A.1.sup id ≤ n := fun A => Finset.sup_le (fun x hx => (A.2.1 x hx).2)
  have hsup_mem : ∀ A : Vtx n k, A.1.sup id ∈ A.1 := by
    intro A
    have hne : A.1.Nonempty := by
      rw [← Finset.card_pos, A.2.2.1]
      omega
    exact (sup_facts hne).1
  have hbound : ∀ A : Vtx n k, max (A.1.sup id) (2 * k - 1) - (2 * k - 1) < n - 2 * k + 2 := by
    intro A
    have hm : max (A.1.sup id) (2 * k - 1) ≤ n := max_le (hsup_le A) (by omega)
    omega
  refine ⟨SimpleGraph.Coloring.mk (fun A => ⟨max (A.1.sup id) (2 * k - 1) - (2 * k - 1), hbound A⟩) ?_⟩
  intro A B hAB heq
  have hdj : Disjoint A.1 B.1 := hAB.2.1.2.2
  have heq' : max (A.1.sup id) (2 * k - 1) - (2 * k - 1) = max (B.1.sup id) (2 * k - 1) - (2 * k - 1) :=
    congrArg Fin.val heq
  by_cases hA : 2 * k - 1 < A.1.sup id
  · have hB : 2 * k - 1 < B.1.sup id := by
      by_contra hc
      rw [max_eq_left hA.le, max_eq_right (not_lt.mp hc)] at heq'
      omega
    rw [max_eq_left hA.le, max_eq_left hB.le] at heq'
    have hAB' : A.1.sup id = B.1.sup id := by omega
    exact Finset.disjoint_left.mp hdj (hsup_mem A) (hAB' ▸ hsup_mem B)
  · have hB : ¬ 2 * k - 1 < B.1.sup id := by
      intro hB
      rw [max_eq_right (not_lt.mp hA), max_eq_left hB.le] at heq'
      omega
    have hsub : A.1 ∪ B.1 ⊆ Finset.Icc 1 (2 * k - 1) := by
      intro z hz
      rw [Finset.mem_Icc]
      rcases Finset.mem_union.mp hz with h | h
      · exact ⟨(A.2.1 z h).1, le_trans (Finset.le_sup (f := id) h) (not_lt.mp hA)⟩
      · exact ⟨(B.2.1 z h).1, le_trans (Finset.le_sup (f := id) h) (not_lt.mp hB)⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdj, A.2.2.1, B.2.2.1, Nat.card_Icc] at this
    omega

theorem thm15 : stmt_thm15 := by
  intro EK EB hrec n k hk hn hQ hcrit
  apply le_antisymm (qg_le_xg EK EB hrec n k hk hn)
  intro A B hAB
  by_contra hQAB
  have hle : QG EK n k ≤ (XG n k).deleteEdges {s(A, B)} := by
    intro U V hUV
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨qg_le_xg EK EB hrec n k hk hn hUV, ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hQAB hUV
    · exact hQAB hUV.symm
  have h1 := SimpleGraph.chromaticNumber_mono _ hle
  have h2 := hcrit A B hAB
  have h3 : (XG n k).chromaticNumber ≤ ((n - 2 * k + 2 : ℕ) : ℕ∞) :=
    (xg_colorable hk (by omega)).chromaticNumber_le
  exact absurd (lt_of_le_of_lt (le_trans hQ h1) (lt_of_lt_of_le h2 h3)) (lt_irrefl _)

/-- Under the hypotheses of Theorem 1.5, two vertices are adjacent in `QG(n,k)` exactly when they form an
almost-interlacing pair. -/
theorem qg_adj_iff {EK EB : ℕ → ℕ → Set (Finset ℕ × Finset ℕ)} (hrec : KSRec EK EB) {n k : ℕ} (hk : 1 ≤ k)
    (hn : 2 * k + 1 ≤ n) (hQ : ((n - 2 * k + 2 : ℕ) : ℕ∞) ≤ (QG EK n k).chromaticNumber)
    (hcrit : ∀ A B, (XG n k).Adj A B →
      ((XG n k).deleteEdges {s(A, B)}).chromaticNumber < (XG n k).chromaticNumber)
    (A B : Vtx n k) : (QG EK n k).Adj A B ↔ A ≠ B ∧ AlmostInter n k A.1 B.1 := by
  rw [thm15 EK EB hrec n k hk hn hQ hcrit]
  rfl

/-- Under the hypotheses of Theorem 1.5, every edge of `QG(n,k)` is critical. -/
theorem qg_critical {EK EB : ℕ → ℕ → Set (Finset ℕ × Finset ℕ)} (hrec : KSRec EK EB) {n k : ℕ} (hk : 1 ≤ k)
    (hn : 2 * k + 1 ≤ n) (hQ : ((n - 2 * k + 2 : ℕ) : ℕ∞) ≤ (QG EK n k).chromaticNumber)
    (hcrit : ∀ A B, (XG n k).Adj A B →
      ((XG n k).deleteEdges {s(A, B)}).chromaticNumber < (XG n k).chromaticNumber) :
    ∀ A B, (QG EK n k).Adj A B →
      ((QG EK n k).deleteEdges {s(A, B)}).chromaticNumber < (QG EK n k).chromaticNumber := by
  rw [thm15 EK EB hrec n k hk hn hQ hcrit]
  exact hcrit

end SGCrit.QGXG
