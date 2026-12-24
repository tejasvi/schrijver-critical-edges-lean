import SGCrit.SpecH
import SGCrit.QGXG.Thm15KS2

/-!
# The equality of Theorem 1.5 of the note with the recursion as its only named input

`qg_le_xg` (every edge of `QG(n,k)` is an edge of `XG(n,k)`, from `KSRec`) and `xg_le_qg` (the converse, from `KSRecInv`)
give `QG(n,k) = XG(n,k)`. For the families `labK`, `labB` defined by the recursion both hypotheses are proved, which
gives `thm15_lab` with no named input.
-/

namespace SGCrit.QGXG

theorem xg_le_qg : stmt_xg_le_qg := by
  intro EK EB hrec n k hk hn A B hAB
  exact ⟨hAB.1, Or.inl ((xg_sub_qg hrec n k hk hn).1 A.1 B.1 hAB.2)⟩

theorem thm15_rec : stmt_thm15_rec := by
  intro EK EB hrec n k hk hn
  exact le_antisymm (qg_le_xg EK EB hrec.1 n k hk hn) (xg_le_qg EK EB hrec.2 n k hk hn)

theorem thm15_ks2_rec : stmt_thm15_ks2_rec := by
  intro EK EB hrec n k hk hn
  rw [xg_eq n k]
  exact thm15_rec EK EB hrec n k hk hn

theorem thm15_lab : stmt_thm15_lab := fun n k hk hn => thm15_rec labK labB ⟨labK_rec, labK_recInv⟩ n k hk hn

theorem critical_rec : stmt_critical_rec := by
  intro EK EB hrec n k hk hn hcrit
  rw [thm15_ks2_rec EK EB hrec n k hk hn]
  exact hcrit

end SGCrit.QGXG
