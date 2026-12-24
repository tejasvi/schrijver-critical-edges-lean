import SGCrit.SpecD

/-!
# Statements: Theorem 1.4 of the note, version 4, second sentence

Theorem 1.4 of the note (version 4), second sentence: for `d ∈ {5, 6, 7}` and `k = ⌊d/2⌋`, some interlacing edge of
`SG(2k+d,k)` is not critical. For `d = 5` the note takes this from [ST20, Theorem 26]: the edge of `SG(9,2)` joining
`{1,5}` and `{3,7}` is not critical.

* `stmt_thm14_second d`: for `k = ⌊d/2⌋`, some interlacing edge of `SG(2k+d,k)` is not critical.
* `stmt_d5_edge`: the vertices `{0,4}` and `{2,6}` of `SG(9,2)` (the note's `{1,5}` and `{3,7}`) form an interlacing
  edge, and this edge is not critical.

Both are proved for `d = 5` with no named input (`d5_edge`, `thm14_second_5`).
-/

namespace SGCrit

/-- Theorem 1.4, second sentence, for this `d`: for `k = ⌊d/2⌋`, some interlacing edge of `SG(2k+d,k)` is not
critical. -/
def stmt_thm14_second (d : ℕ) : Prop :=
  ∃ V W : SGVert (2 * (d / 2) + d) (d / 2), (SG (2 * (d / 2) + d) (d / 2)).Adj V W ∧ Interlacing V.1 W.1 ∧
    ¬ IsCriticalEdge (SG (2 * (d / 2) + d) (d / 2)) s(V, W)

/-- The vertices `{0,4}` and `{2,6}` of `SG(9,2)` (the note's `{1,5}` and `{3,7}`) form an interlacing edge, and this
edge is not critical. -/
def stmt_d5_edge : Prop :=
  ∃ V W : SGVert 9 2, V.1 = {0, 4} ∧ W.1 = {2, 6} ∧ (SG 9 2).Adj V W ∧ Interlacing V.1 W.1 ∧
    ¬ IsCriticalEdge (SG 9 2) s(V, W)

end SGCrit
