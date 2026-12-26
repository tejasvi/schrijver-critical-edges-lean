import SGCrit.D9Thm
import SGCrit.Shape.LongThm

/-!
# The case `d = 9`: critical edges of `SG(2k+9,k)`

These are the two sentences of Theorem 1.4 (iii) of version 8 of the note.

* `d9_critical`: for every `k ≥ 6`, an edge of `SG(2k+9,k)` is critical if and only if it is interlacing.
* `d9_five_critical`: an interlacing edge `VW` of `SG(19,5)` is critical if some two positions outside `V ∪ W` are cyclically consecutive.

Both have no named input. The colourings are those of `SGCrit.D9Thm`; that an edge which is not interlacing is not critical is Theorem 20 of
Simonyi and Tardos (`SGCrit.Fan.ST20_all`). -/

namespace SGCrit

/-- Colourings of `SG(2k+d,k) - VW` with `d + 1` colours for all `k ≥ K` and all interlacing edges give the statement on critical edges. -/
theorem from_of_colouring {d K : ℕ} (h : stmt_from_colouring d K) : stmt_from d K := by
  intro k hk V W hadj
  constructor
  · intro hcrit
    by_contra hnot
    exact Fan.ST20_all (2 * k + d) k V W hadj hnot hcrit
  · intro hil
    refine Shape.critical_of_colouring hadj ?_
    rw [show 2 * k + d - 2 * k + 1 = d + 1 by omega]
    exact h k hk V W hadj hil

/-- Theorem 1.4 (iii), first sentence: for every `k ≥ 6`, an edge of `SG(2k+9,k)` is critical if and only if it is interlacing (with no
named input). -/
theorem d9_critical : stmt_from 9 6 := from_of_colouring d9_colouring

/-- Theorem 1.4 (iii), second sentence: an interlacing edge `VW` of `SG(19,5)` is critical if some two positions outside `V ∪ W` are
cyclically consecutive (with no named input). -/
theorem d9_five_critical : stmt_nineteen_five := fun V W hadj hil hD =>
  Shape.critical_of_colouring hadj (d9_five_colouring V W hadj hil hD)

end SGCrit
