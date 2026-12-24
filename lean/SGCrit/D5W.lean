import SGCrit.D5WCheck
import SGCrit.D5WSem
import SGCrit.SpecE

/-!
# Theorem 1.4 of the note (version 4), second sentence, for `d = 5`

The vertices `V = {0, 4}` and `W = {2, 6}` of `SG(9,2)` (the note's `{1,5}` and `{3,7}`; the case `d = 5`, `k = 2`,
which the note takes from [ST20, Theorem 26]) form an interlacing edge that is not critical, with no named input
(`d5_edge`, `thm14_second_5`).

Proof: the clause list `cnf` (`SGCrit.D5WGen`) says that `SG(9,2) - VW` has a proper colouring with `6` colours in
which `V` and `W` get colour `0` and a clique through `V` that avoids `W` gets fixed colours; an LRAT refutation of it
is checked in the kernel (`SGCrit.D5WCheck`). Hence every proper colouring of `SG(9,2) - VW` with at most `6` colours
gives `V` and `W` different colours and is a proper colouring of `SG(9,2)`, which has one with `7` colours; so
`χ(SG(9,2)) ≤ χ(SG(9,2) - VW)` (`SGCrit.D5WSem`).
-/

namespace SGCrit

/-- The vertices `{0,4}` and `{2,6}` of `SG(9,2)` form an interlacing edge that is not critical (with no named
input). -/
theorem d5_edge : stmt_d5_edge :=
  ⟨D5W.V0, D5W.W0, D5W.V0_val, D5W.W0_val, D5W.V0W0_adj, D5W.V0W0_interlacing,
    D5W.not_critical_of_unsat D5W.cnf_unsat⟩

/-- Theorem 1.4, second sentence, for `d = 5` (with no named input): some interlacing edge of `SG(9,2)` is not
critical. -/
theorem thm14_second_5 : stmt_thm14_second 5 := by
  show ∃ V W : SGVert 9 2, (SG 9 2).Adj V W ∧ Interlacing V.1 W.1 ∧ ¬ IsCriticalEdge (SG 9 2) s(V, W)
  exact ⟨D5W.V0, D5W.W0, D5W.V0W0_adj, D5W.V0W0_interlacing, D5W.not_critical_of_unsat D5W.cnf_unsat⟩

end SGCrit
