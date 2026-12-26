import SGCrit.QGXG.Rec
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Statements: Theorem 1.5 of the note, version 5 (`QG(n,k) = XG(n,k)`)

Version 5 of the note (*Critical edges of Schrijver graphs*) proves in Section 9 that the graphs `QG(n,k)` of Kaiser
and Stehlík [KS17] equal the graphs `XG(n,k)` of almost-interlacing pairs [KS2] (Theorem 1.5). In this part of the
library the cycle `C_n` has vertex set `[n] = {1, …, n}`, as in Section 9 of the note.

* `XG n k`: two vertices of `SG(n,k)` are adjacent when they form an almost-interlacing pair (`AlmostInter`, defined
  through control systems and switching as in Section 9).
* `QG EK n k`: the graph whose edges are given by a family `EK` of ordered pairs (for the label family of Lemma 9.8,
  this is `QG(n,k)`: `AB` is an edge of `QG(n,k)` exactly when `(A, B) ∈ EK(n,k)`).
* `KSRec EK EB` (in `SGCrit.QGXG.Rec`): Lemma 9.8 of the note, the recursion of Kaiser and Stehlík for the labels; it
  is a named input (it describes the construction of [KS17] and is not proved here).
* `stmt_qg_le_xg`: under the recursion, every edge of `QG(n,k)` is an edge of `XG(n,k)`.
* `stmt_thm15`: Theorem 1.5: under the recursion, and with the named inputs `χ(QG(n,k)) ≥ n - 2k + 2` ([KS17,
  Theorem 1]) and "every edge of `XG(n,k)` is critical" ([KS2, Theorem 1.1]), `QG(n,k) = XG(n,k)`. (The bound
  `χ(XG(n,k)) ≤ n - 2k + 2` is proved: `SGCrit.QGXG.xg_colorable`.)

They are proved in `SGCrit.QGXG.Thm15` (`qg_le_xg`, `thm15`; also `qg_adj_iff` and `qg_critical`). `XG n k` is
defined from Section 9 of the note, which identifies its alternators with those of [KS2, Section 3], and so its
almost-interlacing pairs with those of [KS2]. That identification is proved with the definitions of [KS2] as written
there (`SGCrit.QGXG.KS2.almostInter_iff`, `SGCrit.QGXG.xg_eq`; statements in `SGCrit.SpecG`), and
`SGCrit.QGXG.thm15_ks2` proves Theorem 1.5 with the named input [KS2, Theorem 1.1] about the graph of [KS2]. The
statement that `XG(n,k)` is a quadrangulation of `RP^{n-2k}` is not formalized.

`SGCrit.SpecH` states the equality of Theorem 1.5 with one named input, the recursion of Lemma 9.8 with its inclusions
in both directions (`KSRecEq`; version 6 of the note states the lemma in this form): [KS17, Theorem 1] and [KS2,
Theorem 1.1] are not needed for it. `SGCrit.SpecJ` states that the edges are critical, given the lower bound for the chromatic number, and
`SGCrit.SpecK` states this, and the chromatic number, without that hypothesis.
-/

namespace SGCrit.QGXG

/-- The vertices of `SG(n,k)` in the numbering `1, …, n`. -/
abbrev Vtx (n k : ℕ) : Type := {A : Finset ℕ // IsV n k A}

/-- `XG(n,k)`: two vertices are adjacent when they form an almost-interlacing pair. -/
def XG (n k : ℕ) : SimpleGraph (Vtx n k) where
  Adj A B := A ≠ B ∧ AlmostInter n k A.1 B.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, almostInter_symm h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The graph with edge family `EK`: `AB` is an edge when `(A, B)` or `(B, A)` lies in `EK n k`. For the label family
of Lemma 9.8 (which is symmetric) this is `QG(n,k)`. -/
def QG (EK : ℕ → ℕ → Set (Finset ℕ × Finset ℕ)) (n k : ℕ) : SimpleGraph (Vtx n k) where
  Adj A B := A ≠ B ∧ ((A.1, B.1) ∈ EK n k ∨ (B.1, A.1) ∈ EK n k)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Under the recursion of Lemma 9.8, every edge of `QG(n,k)` is an edge of `XG(n,k)` (for `k ≥ 1`, `n ≥ 2k + 1`). -/
def stmt_qg_le_xg : Prop :=
  ∀ EK EB : ℕ → ℕ → Set (Finset ℕ × Finset ℕ), KSRec EK EB → ∀ n k : ℕ, 1 ≤ k → 2 * k + 1 ≤ n →
    QG EK n k ≤ XG n k

/-- **Theorem 1.5** (with named inputs): under the recursion of Lemma 9.8, if `χ(QG(n,k)) ≥ n - 2k + 2` ([KS17,
Theorem 1]) and every edge of `XG(n,k)` is critical ([KS2, Theorem 1.1]), then `QG(n,k) = XG(n,k)`. `XG n k` is
defined from Section 9 of the note, which identifies its alternators with those of [KS2, Section 3], and so its
almost-interlacing pairs with those of [KS2]. That identification is proved with the definitions of [KS2] as written
there (`SGCrit.QGXG.KS2.almostInter_iff`, `SGCrit.QGXG.xg_eq`), and `stmt_thm15_ks2` (in `SGCrit.SpecG`) states
Theorem 1.5 with the named input [KS2, Theorem 1.1] about the graph of [KS2]. The statement that `XG(n,k)` is a
quadrangulation of `RP^{n-2k}` is not formalized. -/
def stmt_thm15 : Prop :=
  ∀ EK EB : ℕ → ℕ → Set (Finset ℕ × Finset ℕ), KSRec EK EB → ∀ n k : ℕ, 1 ≤ k → 2 * k + 1 ≤ n →
    ((n - 2 * k + 2 : ℕ) : ℕ∞) ≤ (QG EK n k).chromaticNumber →
    (∀ A B, (XG n k).Adj A B →
      ((XG n k).deleteEdges {s(A, B)}).chromaticNumber < (XG n k).chromaticNumber) →
    QG EK n k = XG n k

end SGCrit.QGXG
