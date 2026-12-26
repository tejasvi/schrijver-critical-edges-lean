import SGCrit.D8Thm
import SGCrit.Fan.Thms

/-!
# The case `d = 8`: critical edges of `SG(2k+8,k)`

For every `k ≥ 5`, an edge of `SG(2k+8,k)` is critical if and only if it is interlacing (`thm14_all_8`, with no named input). The
colourings are those of `SGCrit.D8Thm`; that an edge which is not interlacing is not critical is Theorem 20 of Simonyi and Tardos
(`SGCrit.Fan.ST20_all`). -/

namespace SGCrit

/-- Theorem 1.4 (i) of version 8 of the note for `d = 8`: for every `k ≥ 5`, an edge of `SG(2k+8,k)` is critical if and only if it is
interlacing (with no named input). -/
theorem thm14_all_8 : stmt_thm14_all 8 := Fan.thm14_all_of_colouring thm14_colouring_8

end SGCrit
