import SGCrit.SpecF
import SGCrit.QGXG.KS2

/-!
# Statements: Theorem 1.5 of the note with the definitions of [KS2]

`SGCrit/SpecF.lean` states Theorem 1.5 with `XG n k` defined from Section 9 of the note. Here `XG(n,k)` is defined
with the definitions of Kaiser and Stehlík [KS2, Sections 2 and 3] as they are written there (`KS2.AlmostInter`, in
`SGCrit/QGXG/KS2.lean`), so that the named input [KS2, Theorem 1.1] is stated about the graph of [KS2] itself.

* `XGks n k`: the graph `XG(n,k)` of [KS2]: `A` and `B` are adjacent when `(A, B)` (or `(B, A)`) is an
  almost-interlacing pair in the sense of [KS2].
* `stmt_xg_eq`: `XGks n k = XG n k`, the identification of the almost-interlacing pairs of [KS2] with those of
  Section 9 of the note.
* `stmt_thm15_ks2`: Theorem 1.5 with the named inputs Lemma 9.8 (`KSRec`), [KS17, Theorem 1] (about `QG(n,k)`) and
  [KS2, Theorem 1.1] (about `XGks n k`).

Proved in `SGCrit.QGXG.Thm15KS2` (`xg_eq`, `thm15_ks2`). `SGCrit.SpecH` states the same equality without the named inputs
[KS17, Theorem 1] and [KS2, Theorem 1.1], from the recursion with its inclusions in both directions (`KSRecEq`), and `SGCrit.SpecK`
states the chromatic number and the critical edges of `XGks n k` with no named input (cf. [KS2, Theorem 1.1]).
-/

namespace SGCrit.QGXG

/-- `XG(n,k)` of [KS2, Section 3]: two vertices `A`, `B` are adjacent when `(A, B)` or `(B, A)` is an almost-interlacing
pair in the sense of [KS2] (`KS2.AlmostInter`). -/
def XGks (n k : ℕ) : SimpleGraph (Vtx n k) := SimpleGraph.fromRel (fun A B => KS2.AlmostInter n k A.1 B.1)

/-- The graph `XG(n,k)` of [KS2] is the graph `XG n k` of Section 9 of the note. -/
def stmt_xg_eq : Prop := ∀ n k : ℕ, XGks n k = XG n k

/-- **Theorem 1.5** with the named input [KS2, Theorem 1.1] stated in the definitions of [KS2]: under the recursion of
Lemma 9.8 (`KSRec`), if `χ(QG(n,k)) ≥ n - 2k + 2` ([KS17, Theorem 1], about the graph `QG EK n k` of the label family
`EK`) and every edge of the graph `XG(n,k)` of [KS2] is critical ([KS2, Theorem 1.1]), then `QG(n,k)` is that graph.
(`KSRec` and the input from [KS17] are stated through the note's reading of the construction of [KS17], as in
`SGCrit.SpecF`.) -/
def stmt_thm15_ks2 : Prop :=
  ∀ EK EB : ℕ → ℕ → Set (Finset ℕ × Finset ℕ), KSRec EK EB → ∀ n k : ℕ, 1 ≤ k → 2 * k + 1 ≤ n →
    ((n - 2 * k + 2 : ℕ) : ℕ∞) ≤ (QG EK n k).chromaticNumber →
    (∀ A B, (XGks n k).Adj A B →
      ((XGks n k).deleteEdges {s(A, B)}).chromaticNumber < (XGks n k).chromaticNumber) →
    QG EK n k = XGks n k

end SGCrit.QGXG
