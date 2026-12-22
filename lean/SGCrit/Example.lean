import SGCrit.Special

/-!
# Example 2.2 of the note

In `SG(9,3)` let `V = {1,4,7}` and `W = {2,6,9}` (here `{0,3,6}` and `{1,5,8}`). The special edge `{X, Y}` with
`X = {1,4,6}` and `Y = {2,7,9}` (here `{0,3,5}` and `{1,6,8}`) has `c_e = 5` (here `4`) of type B, and `Z_e = Y`.
This file checks that `Edge.IsZe` gives exactly this.
-/

namespace SGCrit

namespace Example

/-- `V = {1,4,7}` of Example 2.2. -/
def V93 : Finset (Fin 9) := {0, 3, 6}

/-- `W = {2,6,9}` of Example 2.2. -/
def W93 : Finset (Fin 9) := {1, 5, 8}

/-- The edge `VW` of Example 2.2 (`V` is regular and contains the first position). -/
def E93 : Edge 9 3 where
  V := V93
  W := W93
  indV := by unfold CycIndep; decide
  indW := by unfold CycIndep; decide
  cardV := by decide
  cardW := by decide
  disj := by decide
  reg := by unfold IsRegular; decide
  npos := by decide
  zero_mem := by decide

/-- Example 2.2: `Z_e = Y = {2,7,9}` and `c_e = 5` (0-based: `{1,6,8}` and `4`); `c_e` has type B. -/
theorem example_2_2 : E93.IsZe {1, 6, 8} 4 ∧ cycSucc (4 : Fin 9) ∉ E93.V := by
  refine ⟨⟨{0, 3, 5}, {1, 6, 8}, ⟨by decide, by decide, by decide, by decide, by decide,
    by unfold CycIndep; decide, by unfold CycIndep; decide⟩, by decide, by decide, by decide, by decide,
    by decide⟩, by decide⟩

end Example

end SGCrit
