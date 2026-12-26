import SGCrit.D8.CovBase
import SGCrit.D8.CovSmall
import SGCrit.SpecD
import Mathlib.Tactic.IntervalCases

/-!
# The case `d = 8`: every interlacing edge of `SG(2k+8,k)`, `k ≥ 5`, is critical (colouring part)

For every `k ≥ 5` and every interlacing edge `VW` of `SG(2k+8,k)` the graph `SG(2k+8,k) - VW` has a proper colouring with nine colours
(`thm14_colouring_8`, with no named input). By `SGCrit.Shape` it is enough to show that the words with eight entries and sum `2k` are good.
The words with sum `10` lie above rotated or reversed certified words (`SGCrit.D8.good10`), and so do the words with entries at most `2` and
sum `12` or `14`. A word with sum at least `12` and an entry `≥ 3` is reduced by the contraction lemma (`good_levels`). If all entries are
at most `2`, the sum is at most `16`, and for sum `16` Theorem 1.1 applies (`good_top`).
-/

namespace SGCrit

open SGCrit.Shape

theorem d8_words : ∀ k, 5 ≤ k → ∀ a : List ℕ, a.length = 8 → a.sum = 2 * k → Good 9 a := by
  apply good_levels (K := 5) D8.good10
  intro k hk a hl hs h2
  have h3 := sum_le_of_small hl h2
  have hk8 : k ≤ 8 := by omega
  interval_cases k
  · exact D8.good12 a hl hs h2
  · exact D8.good14 a hl hs h2
  · exact good_top (d := 8) (by norm_num) hl hs h2

/-- Theorem 1.4 (i) of version 8 of the note for `d = 8`, colouring part (the "if" direction; with no named input): for `k ≥ 5` and every
interlacing edge `VW` of `SG(2k+8,k)`, the graph `SG(2k+8,k) - VW` has a proper colouring with nine colours. -/
theorem thm14_colouring_8 : stmt_thm14_colouring 8 := fun k hk V W hadj hil =>
  colorable_of_good (d := 8) (by norm_num) (d8_words k (by omega)) (2 * k + 8) rfl V W hadj hil

end SGCrit
