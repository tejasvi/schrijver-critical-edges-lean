import SGCrit.SpecG
import SGCrit.QGXG.Lab

/-!
# Statements: the equality of Theorem 1.5 of the note with the recursion as its only named input

Version 6 of the note proves `QG(n,k) = XG(n,k)` (Proposition 9.11) from the recursion of Lemma 9.8. Version 5 proved the
inclusion `QG(n,k) ⊆ XG(n,k)` in this way and deduced the equality from two further results, [KS17, Theorem 1] and [KS2,
Theorem 1.1], which are not needed for the equality.

* `KSRecEq EK EB`: the recursion of Lemma 9.8 with its inclusions in both directions, as far as they are used:
  `KSRec`, and `KSRecInv` for the opposite ones. In version 6 of the note, parts (1) and (3) of the lemma are
  equalities and part (2) is `E_1 ∪ E_2 ∪ E_4 ⊆ EB(n,k) ⊆ E_1 ∪ E_2 ∪ E_3 ∪ E_4`; `KSRecEq` follows from this (it
  leaves out the non-singularity condition in `E_3`). It describes the construction of [KS17] and is not proved here.
  It is the only named input of the statements below, except the last.
* `stmt_xg_le_qg`: every edge of `XG(n,k)` is an edge of `QG(n,k)`.
* `stmt_thm15_rec`: the equality `QG(n,k) = XG(n,k)` of Theorem 1.5, with `KSRecEq` as the only named input.
* `stmt_thm15_ks2_rec`: the same with `XG(n,k)` as defined in [KS2] (`XGks`).
* `stmt_thm15_lab`: with no named input, the graph defined in Lean by the recursion (`QG labK n k`) is `XG(n,k)`.
* `stmt_critical_rec`: with `KSRecEq` and [KS2, Theorem 1.1] as named inputs, every edge of `QG(n,k)` is critical
  (part of the second sentence of Theorem 1.5). `SGCrit.SpecJ` has a version that needs only the lower bound for the
  chromatic number instead of [KS2, Theorem 1.1], and `SGCrit.SpecK` one whose only named input is `KSRecEq`.

They are proved in `SGCrit.QGXG.Thm15Rec`. The statement of Theorem 1.5 that `XG(n,k)` is a quadrangulation of `RP^{n-2k}` is
not formalized.
-/

namespace SGCrit.QGXG

/-- The recursion of Lemma 9.8 of the note for the labels of the edges of `QK(n,k)` and of the ball `QB^black(n,k)` of
[KS17], with its inclusions in both directions, as far as they are used (`KSRec` and `KSRecInv`). -/
def KSRecEq (EK EB : ℕ → ℕ → Set (Finset ℕ × Finset ℕ)) : Prop := KSRec EK EB ∧ KSRecInv EK EB

/-- Under `KSRecInv`, every edge of `XG(n,k)` is an edge of `QG(n,k)` (for `k ≥ 1`, `n ≥ 2k + 1`). -/
def stmt_xg_le_qg : Prop :=
  ∀ EK EB : ℕ → ℕ → Set (Finset ℕ × Finset ℕ), KSRecInv EK EB → ∀ n k : ℕ, 1 ≤ k → 2 * k + 1 ≤ n →
    XG n k ≤ QG EK n k

/-- **Theorem 1.5**, the equality, with the recursion `KSRecEq` as its only named input: `QG(n,k) = XG(n,k)` for `k ≥ 1` and
`n ≥ 2k + 1`. -/
def stmt_thm15_rec : Prop :=
  ∀ EK EB : ℕ → ℕ → Set (Finset ℕ × Finset ℕ), KSRecEq EK EB → ∀ n k : ℕ, 1 ≤ k → 2 * k + 1 ≤ n →
    QG EK n k = XG n k

/-- **Theorem 1.5**, the equality, with the recursion `KSRecEq` as its only named input, for the graph `XG(n,k)` as
defined in [KS2]. -/
def stmt_thm15_ks2_rec : Prop :=
  ∀ EK EB : ℕ → ℕ → Set (Finset ℕ × Finset ℕ), KSRecEq EK EB → ∀ n k : ℕ, 1 ≤ k → 2 * k + 1 ≤ n →
    QG EK n k = XGks n k

/-- With no named input: the graph defined by the recursion is `XG(n,k)`, for `k ≥ 1` and `n ≥ 2k + 1`. -/
def stmt_thm15_lab : Prop :=
  ∀ n k : ℕ, 1 ≤ k → 2 * k + 1 ≤ n → QG labK n k = XG n k

/-- Under the recursion, if every edge of the graph `XG(n,k)` of [KS2] is critical ([KS2, Theorem 1.1]), then every edge
of `QG(n,k)` is critical. -/
def stmt_critical_rec : Prop :=
  ∀ EK EB : ℕ → ℕ → Set (Finset ℕ × Finset ℕ), KSRecEq EK EB → ∀ n k : ℕ, 1 ≤ k → 2 * k + 1 ≤ n →
    (∀ A B, (XGks n k).Adj A B →
      ((XGks n k).deleteEdges {s(A, B)}).chromaticNumber < (XGks n k).chromaticNumber) →
    ∀ A B, (QG EK n k).Adj A B →
      ((QG EK n k).deleteEdges {s(A, B)}).chromaticNumber < (QG EK n k).chromaticNumber

end SGCrit.QGXG
