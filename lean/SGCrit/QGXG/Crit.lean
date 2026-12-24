import SGCrit.SpecJ
import SGCrit.QGXG.ColInd
import SGCrit.QGXG.Thm15Rec

/-!
# The edges of `XG(n,k)` are critical, given the lower bound for the chromatic number

The statements of `SGCrit.SpecJ`, from the colouring `exists_col` of `SGCrit.QGXG.ColInd`.
-/

namespace SGCrit.QGXG

/-- **`XG(n,k)` without an edge has a proper colouring with `n - 2k + 1` colours**, with no named input. -/
theorem xg_colouring : stmt_xg_colouring := by
  intro n k hk A B hAB
  obtain ⟨f, hr, hf⟩ := exists_col n k hk A.1 B.1 hAB.2
  refine ⟨SimpleGraph.Coloring.mk (fun X => (⟨f X.1, Nat.lt_succ_of_le (hr X.1)⟩ : Fin (n - 2 * k + 1))) ?_⟩
  intro X Y hXY he
  rw [SimpleGraph.deleteEdges_adj] at hXY
  have h1 : f X.1 = f Y.1 := congrArg Fin.val he
  apply hXY.2
  rw [Set.mem_singleton_iff, Sym2.eq_iff]
  rcases hf.2 X.1 Y.1 hXY.1.2 h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact Or.inl ⟨Subtype.ext h2, Subtype.ext h3⟩
  · exact Or.inr ⟨Subtype.ext h2, Subtype.ext h3⟩

theorem xgks_colouring : stmt_xgks_colouring := by
  intro n k hk
  rw [xg_eq n k]
  exact xg_colouring n k hk

/-- A colouring with one colour less than the lower bound makes the edge critical. -/
theorem lt_of_colouring {α : Type*} {G H : SimpleGraph α} {m : ℕ} (hG : ((m + 2 : ℕ) : ℕ∞) ≤ G.chromaticNumber)
    (hH : H.Colorable (m + 1)) : H.chromaticNumber < G.chromaticNumber := by
  refine lt_of_le_of_lt hH.chromaticNumber_le (lt_of_lt_of_le ?_ hG)
  exact_mod_cast Nat.lt_succ_self (m + 1)

/-- Every edge of `XG(n,k)` is critical if `χ(XG(n,k)) ≥ n - 2k + 2`. -/
theorem xg_critical : stmt_xg_critical := fun n k hk hlow A B hAB => lt_of_colouring hlow (xg_colouring n k hk A B hAB)

/-- The same for the graph `XG(n,k)` as defined in [KS2]. -/
theorem xgks_critical : stmt_xgks_critical := by
  intro n k hk
  rw [xg_eq n k]
  exact xg_critical n k hk

/-- Part of the second sentence of Theorem 1.5: every edge of `QG(n,k)` is critical, with the recursion and the lower bound
`χ(QG(n,k)) ≥ n - 2k + 2` as named inputs. -/
theorem qg_critical_rec : stmt_qg_critical_rec := by
  intro EK EB hrec n k hk hn hlow
  rw [thm15_rec EK EB hrec n k hk hn] at hlow ⊢
  exact xg_critical n k hk hlow

end SGCrit.QGXG
