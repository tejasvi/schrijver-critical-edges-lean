import SGCrit.SpecK
import SGCrit.QGXG.Crit
import SGCrit.QGXG.Low.Bound

/-!
# The chromatic number and the critical edges of `XG(n,k)`, and the consequences for `QG(n,k)`

The statements of `SGCrit.SpecK`: the lower bound for the chromatic number is `xg_not_colorable` (`Low.not_colorable` for
`n ≥ 2k + 1`), the upper bound `xg_colorable`, and the colouring of `XG(n,k)` without an edge `xg_colouring` (used through
`xg_critical`).
-/

namespace SGCrit.QGXG

/-- `XG(n,k)` has no proper colouring with `n - 2k + 1` colours, for `k ≥ 1` and `n ≥ 2k`. -/
theorem xg_not_colorable {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) : ¬ (XG n k).Colorable (n - 2 * k + 1) := by
  rcases Nat.eq_or_lt_of_le hn with h | h
  · -- `n = 2k`: the two vertices are adjacent
    subst h
    rintro ⟨C⟩
    have hO := Low.isV_Od k
    have hE := Low.isV_Ev k
    have h1 : AlmostInter (2 * k) k (Low.Od k) (Low.Ev k) :=
      almostInter_pred hO hE (almostInter_odd hk ⟨hO.succ, hE.succ, Low.disj_Od_Ev k⟩)
    have hne : (⟨Low.Od k, hO⟩ : Vtx (2 * k) k) ≠ ⟨Low.Ev k, hE⟩ := by
      intro e
      have e2 : Low.Od k = Low.Ev k := congrArg Subtype.val e
      obtain ⟨z, hz⟩ := hO.nonempty hk
      exact Finset.disjoint_left.mp (Low.disj_Od_Ev k) hz (e2 ▸ hz)
    have hA : (XG (2 * k) k).Adj ⟨Low.Od k, hO⟩ ⟨Low.Ev k, hE⟩ := ⟨hne, h1⟩
    refine C.valid hA (Fin.ext ?_)
    have h2 := (C ⟨Low.Od k, hO⟩).isLt
    have h3 := (C ⟨Low.Ev k, hE⟩).isLt
    omega
  · exact Low.not_colorable hk h

/-- `χ(XG(n,k)) = n - 2k + 2`. -/
theorem xg_chromatic : stmt_xg_chromatic := by
  intro n k hk hn
  apply le_antisymm (xg_colorable hk hn).chromaticNumber_le
  have h3 : ((n - 2 * k + 1 : ℕ) : ℕ∞) < (XG n k).chromaticNumber :=
    not_le.mp (fun h => xg_not_colorable hk hn (SimpleGraph.chromaticNumber_le_iff_colorable.mp h))
  have e : ((n - 2 * k + 2 : ℕ) : ℕ∞) = ((n - 2 * k + 1 : ℕ) : ℕ∞) + 1 := by
    push_cast
    ring
  rw [e]
  exact (ENat.add_one_le_iff (ENat.natCast_ne_top _)).2 h3

/-- **Every edge of `XG(n,k)` is critical**, with no named input. -/
theorem xg_critical_all : stmt_xg_critical_all := by
  intro n k hk A B hAB
  have hn : 2 * k ≤ n := le_of_pair hAB.2.1 (union_le hAB.2.1)
  exact xg_critical n k hk (le_of_eq (xg_chromatic n k hk hn).symm) A B hAB

/-- The chromatic number and the critical edges of the graph `XG(n,k)` as defined in [KS2]. -/
theorem xgks_all : stmt_xgks_all := by
  intro n k hk hn
  rw [xg_eq n k]
  exact ⟨xg_chromatic n k hk hn, xg_critical_all n k hk⟩

/-- **Theorem 1.5** with the recursion as its only named input (without the statement on the quadrangulation). -/
theorem thm15_all : stmt_thm15_all := by
  intro EK EB hrec n k hk hn
  refine ⟨thm15_rec EK EB hrec n k hk hn, ?_⟩
  rw [thm15_rec EK EB hrec n k hk hn]
  exact ⟨xg_chromatic n k hk (by omega), xg_critical_all n k hk⟩

/-- The same for the graph defined by the recursion, with no named input. -/
theorem lab_all : stmt_lab_all := fun n k hk hn => thm15_all labK labB ⟨labK_rec, labK_recInv⟩ n k hk hn

end SGCrit.QGXG
