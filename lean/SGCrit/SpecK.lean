import SGCrit.SpecJ

/-!
# Statements: the chromatic number and the critical edges of `XG(n,k)`, and the consequences for `QG(n,k)`

Kaiser and Stehlík [KS2, Theorem 1.1] show that `χ(XG(n,k)) = n - 2k + 2` and that every edge of `XG(n,k)` is critical. The
statements of `SGCrit.SpecJ` on critical edges have the lower bound `χ(XG(n,k)) ≥ n - 2k + 2`, or the one for `QG(n,k)`, as a
hypothesis. Here this hypothesis is removed: the lower bound is proved by counting modulo 2, without topology
(`SGCrit.QGXG.Low.Bound`). In [KS2, Section 4] it is deduced from Stiebitz's theorem on generalised Mycielski graphs; the
credits are given in `SGCrit.QGXG.Low.Bound`. An edge is critical if deleting it decreases the chromatic number.

* `stmt_xg_chromatic`: `χ(XG(n,k)) = n - 2k + 2` for `k ≥ 1` and `n ≥ 2k` (Proposition 9.16 of version 7 of the note).
* `stmt_xg_critical_all`: every edge of `XG(n,k)`, `k ≥ 1`, is critical, with no named input, like the chromatic number.
* `stmt_xgks_all`: both statements for the graph `XG(n,k)` as defined in [KS2] (`XGks`).
* `stmt_thm15_all`: with the recursion for the labels of `QG(n,k)` (`KSRecEq`) as the only named input, `QG(n,k) = XG(n,k)`, its
  chromatic number is `n - 2k + 2`, and every edge of it is critical, for `k ≥ 1` and `n ≥ 2k + 1`. This is Theorem 1.5 of the
  note except for the statement that `XG(n,k)` is a quadrangulation of `RP^{n-2k}`, which is not formalized.
* `stmt_lab_all`: the same for the graph defined in Lean by the recursion (`QG labK n k`), with no named input.

They are proved in `SGCrit.QGXG.CritAll`.
-/

namespace SGCrit.QGXG

/-- `χ(XG(n,k)) = n - 2k + 2` for `k ≥ 1` and `n ≥ 2k` (with no named input). -/
def stmt_xg_chromatic : Prop :=
  ∀ n k : ℕ, 1 ≤ k → 2 * k ≤ n → (XG n k).chromaticNumber = ((n - 2 * k + 2 : ℕ) : ℕ∞)

/-- Every edge of `XG(n,k)`, `k ≥ 1`, is critical (with no named input). -/
def stmt_xg_critical_all : Prop :=
  ∀ n k : ℕ, 1 ≤ k → ∀ A B : Vtx n k, (XG n k).Adj A B →
    ((XG n k).deleteEdges {s(A, B)}).chromaticNumber < (XG n k).chromaticNumber

/-- The same two statements for the graph `XG(n,k)` as defined in [KS2] (with no named input; cf. [KS2, Theorem 1.1]). -/
def stmt_xgks_all : Prop :=
  ∀ n k : ℕ, 1 ≤ k → 2 * k ≤ n → (XGks n k).chromaticNumber = ((n - 2 * k + 2 : ℕ) : ℕ∞) ∧
    ∀ A B : Vtx n k, (XGks n k).Adj A B →
      ((XGks n k).deleteEdges {s(A, B)}).chromaticNumber < (XGks n k).chromaticNumber

/-- **Theorem 1.5** with the recursion `KSRecEq` as its only named input (without the statement on the quadrangulation):
`QG(n,k) = XG(n,k)`, the chromatic number of `QG(n,k)` is `n - 2k + 2`, and every edge of `QG(n,k)` is critical, for `k ≥ 1` and
`n ≥ 2k + 1`. -/
def stmt_thm15_all : Prop :=
  ∀ EK EB : ℕ → ℕ → Set (Finset ℕ × Finset ℕ), KSRecEq EK EB → ∀ n k : ℕ, 1 ≤ k → 2 * k + 1 ≤ n →
    QG EK n k = XG n k ∧ (QG EK n k).chromaticNumber = ((n - 2 * k + 2 : ℕ) : ℕ∞) ∧
      ∀ A B : Vtx n k, (QG EK n k).Adj A B →
        ((QG EK n k).deleteEdges {s(A, B)}).chromaticNumber < (QG EK n k).chromaticNumber

/-- With no named input: the graph defined by the recursion is `XG(n,k)`, its chromatic number is `n - 2k + 2`, and every edge
of it is critical, for `k ≥ 1` and `n ≥ 2k + 1`. -/
def stmt_lab_all : Prop :=
  ∀ n k : ℕ, 1 ≤ k → 2 * k + 1 ≤ n →
    QG labK n k = XG n k ∧ (QG labK n k).chromaticNumber = ((n - 2 * k + 2 : ℕ) : ℕ∞) ∧
      ∀ A B : Vtx n k, (QG labK n k).Adj A B →
        ((QG labK n k).deleteEdges {s(A, B)}).chromaticNumber < (QG labK n k).chromaticNumber

end SGCrit.QGXG
