import SGCrit.SpecH

/-!
# Statements: the edges of `XG(n,k)` are critical, given the lower bound for the chromatic number

Kaiser and Stehlík [KS2, Theorem 1.1] show that `χ(XG(n,k)) = n - 2k + 2` and that every edge of `XG(n,k)` is critical. Here
the second part is proved from the lower bound for the chromatic number. The colouring that it needs is constructed with no
named input, by a self-contained proof, an induction on `n` (`SGCrit.QGXG.exists_col`; Proposition 9.13 of version 6 of the
note, cf. [KS2, Theorem 1.1]).

* `stmt_xg_colouring`: for `k ≥ 1` and every edge `AB` of `XG(n,k)`, the graph `XG(n,k) - AB` has a proper colouring with
  `n - 2k + 1` colours; `stmt_xgks_colouring`: the same for the graph `XG(n,k)` as defined in [KS2] (`XGks`).
* `stmt_xg_critical`: if `χ(XG(n,k)) ≥ n - 2k + 2`, then every edge of `XG(n,k)` is critical; `stmt_xgks_critical`: the same
  for the graph as defined in [KS2], that is, for given `n` and `k` the first part of [KS2, Theorem 1.1] implies the second.
* `stmt_qg_critical_rec`: with two named inputs, the recursion for the labels of `QG(n,k)` (`KSRecEq`) and the lower bound
  `χ(QG(n,k)) ≥ n - 2k + 2` ([KS17, Theorem 1]), every edge of `QG(n,k)` is critical. This is part of the second sentence of
  Theorem 1.5, without [KS2, Theorem 1.1] as a named input. The statement of Theorem 1.5 that `XG(n,k)` is a quadrangulation
  of `RP^{n-2k}` is not formalized.

They are proved in `SGCrit.QGXG.Crit`. The lower bound for the chromatic number is proved in `SGCrit.QGXG.Low.Bound` (version 9
of this record); `SGCrit.SpecK` has the statements without this hypothesis.
-/

namespace SGCrit.QGXG

/-- For `k ≥ 1` and every edge `AB` of `XG(n,k)`, the graph `XG(n,k) - AB` has a proper colouring with `n - 2k + 1` colours
(with no named input). -/
def stmt_xg_colouring : Prop :=
  ∀ n k : ℕ, 1 ≤ k → ∀ A B : Vtx n k, (XG n k).Adj A B → ((XG n k).deleteEdges {s(A, B)}).Colorable (n - 2 * k + 1)

/-- The same for the graph `XG(n,k)` as defined in [KS2] (with no named input). -/
def stmt_xgks_colouring : Prop :=
  ∀ n k : ℕ, 1 ≤ k → ∀ A B : Vtx n k, (XGks n k).Adj A B → ((XGks n k).deleteEdges {s(A, B)}).Colorable (n - 2 * k + 1)

/-- If `χ(XG(n,k)) ≥ n - 2k + 2`, then every edge of `XG(n,k)` is critical. -/
def stmt_xg_critical : Prop :=
  ∀ n k : ℕ, 1 ≤ k → ((n - 2 * k + 2 : ℕ) : ℕ∞) ≤ (XG n k).chromaticNumber → ∀ A B : Vtx n k, (XG n k).Adj A B →
    ((XG n k).deleteEdges {s(A, B)}).chromaticNumber < (XG n k).chromaticNumber

/-- The same for the graph `XG(n,k)` as defined in [KS2]: its lower bound for the chromatic number (the first part of [KS2,
Theorem 1.1]) implies that every edge is critical (the second part), for given `n` and `k ≥ 1`. -/
def stmt_xgks_critical : Prop :=
  ∀ n k : ℕ, 1 ≤ k → ((n - 2 * k + 2 : ℕ) : ℕ∞) ≤ (XGks n k).chromaticNumber → ∀ A B : Vtx n k, (XGks n k).Adj A B →
    ((XGks n k).deleteEdges {s(A, B)}).chromaticNumber < (XGks n k).chromaticNumber

/-- With the recursion for the labels of `QG(n,k)` (`KSRecEq`) and the lower bound `χ(QG(n,k)) ≥ n - 2k + 2` ([KS17,
Theorem 1]) as named inputs, every edge of `QG(n,k)` is critical, for `k ≥ 1` and `n ≥ 2k + 1`. -/
def stmt_qg_critical_rec : Prop :=
  ∀ EK EB : ℕ → ℕ → Set (Finset ℕ × Finset ℕ), KSRecEq EK EB → ∀ n k : ℕ, 1 ≤ k → 2 * k + 1 ≤ n →
    ((n - 2 * k + 2 : ℕ) : ℕ∞) ≤ (QG EK n k).chromaticNumber → ∀ A B : Vtx n k, (QG EK n k).Adj A B →
      ((QG EK n k).deleteEdges {s(A, B)}).chromaticNumber < (QG EK n k).chromaticNumber

end SGCrit.QGXG
