import SGCrit.D9.CovBase
import SGCrit.D9.CovSmall
import Mathlib.Tactic.IntervalCases

/-!
# The case `d = 9`: colourings for `SG(2k+9,k) - VW`

* `d9_colouring`: for every `k ≥ 6` and every interlacing edge `VW` of `SG(2k+9,k)` the graph `SG(2k+9,k) - VW` has a proper colouring with
  ten colours.
* `d9_five_colouring`: the same for `k = 5`, that is, for `SG(19,5)`, if some two positions outside `V ∪ W` are cyclically consecutive.

Both have no named input. By `SGCrit.Shape` it is enough to show that the words with nine entries and sum `2k` are good, for `k = 5` only
those with an entry `0`. The words with sum `10` and an entry `0` lie above rotated or reversed certified words (`SGCrit.D9.good10`), and
so do the words with sum `12` and positive entries (`SGCrit.D9.good12p`) and the words with entries at most `2` and sum `12`, `14` or `16`.
This gives all words with sum `12` (`good_step`). A word with sum at least `14` and an entry `≥ 3` is reduced by the contraction lemma
(`good_levels`). If all entries are at most `2`, the sum is at most `18`, and for sum `18` Theorem 1.1 applies (`good_top`).

The interlacing edges of `SG(19,5)` that are not covered have the word `(1,1,1,1,1,1,1,1,2)`: up to rotation this is one edge. Whether it is
critical is not decided here. -/

namespace SGCrit

open SGCrit.Shape

theorem d9_words : ∀ k, 6 ≤ k → ∀ a : List ℕ, a.length = 9 → a.sum = 2 * k → Good 10 a := by
  apply good_levels (K := 6) (good_step (s := 10) D9.good10 D9.good12 D9.good12p)
  intro k hk a hl hs h2
  have h3 := sum_le_of_small hl h2
  have hk9 : k ≤ 9 := by omega
  interval_cases k
  · exact D9.good14 a hl hs h2
  · exact D9.good16 a hl hs h2
  · exact good_top (d := 9) (by norm_num) hl hs h2

/-- For `k ≥ 6` and every interlacing edge `VW` of `SG(2k+9,k)`, the graph `SG(2k+9,k) - VW` has a proper colouring with ten colours (with
no named input). -/
theorem d9_colouring : stmt_from_colouring 9 6 := fun k hk V W hadj hil =>
  colorable_of_good (d := 9) (by norm_num) (d9_words k hk) (2 * k + 9) rfl V W hadj hil

/-- For every interlacing edge `VW` of `SG(19,5)` such that some two positions outside `V ∪ W` are cyclically consecutive, the graph
`SG(19,5) - VW` has a proper colouring with ten colours (with no named input). -/
theorem d9_five_colouring : stmt_nineteen_five_colouring := fun V W hadj hil hD =>
  colorable_of_good_zero (n := 19) (k := 5) (d := 9) (by norm_num) D9.good10 rfl V W hadj hil hD

end SGCrit
