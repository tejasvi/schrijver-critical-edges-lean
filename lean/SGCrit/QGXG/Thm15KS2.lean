import SGCrit.SpecG
import SGCrit.QGXG.Thm15

/-!
# Theorem 1.5 with the definitions of [KS2]

`xg_eq`: the graph `XG(n,k)` of [KS2] is the graph `XG n k` of Section 9 of the note (by `KS2.almostInter_iff`).
`thm15_ks2`: Theorem 1.5 with the named input [KS2, Theorem 1.1] stated about the graph of [KS2]; under the same
hypotheses, `qg_adj_iff_ks2` (adjacency in `QG(n,k)` is almost-interlacing in the sense of [KS2]) and
`qg_critical_ks2` (every edge of `QG(n,k)` is critical).
-/

namespace SGCrit.QGXG

theorem xg_eq : stmt_xg_eq := by
  intro n k
  ext A B
  rw [XGks, SimpleGraph.fromRel_adj]
  change (A ≠ B ∧ (KS2.AlmostInter n k A.1 B.1 ∨ KS2.AlmostInter n k B.1 A.1)) ↔
    (A ≠ B ∧ AlmostInter n k A.1 B.1)
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, KS2.almostInter_iff.mp h⟩
    · exact ⟨hne, almostInter_symm (KS2.almostInter_iff.mp h)⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inl (KS2.almostInter_iff.mpr h)⟩

theorem thm15_ks2 : stmt_thm15_ks2 := by
  intro EK EB hrec n k hk hn hQ hcrit
  rw [xg_eq n k] at hcrit ⊢
  exact thm15 EK EB hrec n k hk hn hQ hcrit

/-- Under the hypotheses of `stmt_thm15_ks2`, two vertices are adjacent in `QG(n,k)` exactly when they form an
almost-interlacing pair in the sense of [KS2]. -/
theorem qg_adj_iff_ks2 {EK EB : ℕ → ℕ → Set (Finset ℕ × Finset ℕ)} (hrec : KSRec EK EB) {n k : ℕ} (hk : 1 ≤ k)
    (hn : 2 * k + 1 ≤ n) (hQ : ((n - 2 * k + 2 : ℕ) : ℕ∞) ≤ (QG EK n k).chromaticNumber)
    (hcrit : ∀ A B, (XGks n k).Adj A B →
      ((XGks n k).deleteEdges {s(A, B)}).chromaticNumber < (XGks n k).chromaticNumber)
    (A B : Vtx n k) : (QG EK n k).Adj A B ↔ A ≠ B ∧ KS2.AlmostInter n k A.1 B.1 := by
  rw [thm15_ks2 EK EB hrec n k hk hn hQ hcrit, XGks, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h⟩
    · exact ⟨hne, KS2.almostInter_iff.mpr (almostInter_symm (KS2.almostInter_iff.mp h))⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inl h⟩

/-- Under the hypotheses of `stmt_thm15_ks2`, every edge of `QG(n,k)` is critical. -/
theorem qg_critical_ks2 {EK EB : ℕ → ℕ → Set (Finset ℕ × Finset ℕ)} (hrec : KSRec EK EB) {n k : ℕ} (hk : 1 ≤ k)
    (hn : 2 * k + 1 ≤ n) (hQ : ((n - 2 * k + 2 : ℕ) : ℕ∞) ≤ (QG EK n k).chromaticNumber)
    (hcrit : ∀ A B, (XGks n k).Adj A B →
      ((XGks n k).deleteEdges {s(A, B)}).chromaticNumber < (XGks n k).chromaticNumber) :
    ∀ A B, (QG EK n k).Adj A B →
      ((QG EK n k).deleteEdges {s(A, B)}).chromaticNumber < (QG EK n k).chromaticNumber := by
  rw [thm15_ks2 EK EB hrec n k hk hn hQ hcrit]
  exact hcrit

end SGCrit.QGXG
