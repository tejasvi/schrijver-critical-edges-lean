import SGCrit.D8.C2
import SGCrit.D8.C3
import SGCrit.D8.C4a
import SGCrit.D8.C4b
import SGCrit.D8.C4c
import SGCrit.D8.C5a
import SGCrit.D8.C5b
import SGCrit.D8.C5c
import SGCrit.D8.C5d
import SGCrit.D8.C5e
import SGCrit.D8.C5f
import SGCrit.D8.C6
import SGCrit.D8.C7

/-! All certified words for `d = 8`. -/

namespace SGCrit.D8

open SGCrit.Shape

/-- The words of the certificates, one list for each module. -/
def certWords : List (List (List ℕ)) :=
  [C2.map Prod.fst,
    C3.map Prod.fst,
    C4a.map Prod.fst,
    C4b.map Prod.fst,
    C4c.map Prod.fst,
    C5a.map Prod.fst,
    C5b.map Prod.fst,
    C5c.map Prod.fst,
    C5d.map Prod.fst,
    C5e.map Prod.fst,
    C5f.map Prod.fst,
    C6.map Prod.fst,
    C7.map Prod.fst]

theorem certWords_good : ∀ l ∈ certWords, ∀ a ∈ l, Good 9 a := by
  intro l hl
  unfold certWords at hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C2_good
  · exact C3_good
  · exact C4a_good
  · exact C4b_good
  · exact C4c_good
  · exact C5a_good
  · exact C5b_good
  · exact C5c_good
  · exact C5d_good
  · exact C5e_good
  · exact C5f_good
  · exact C6_good
  · exact C7_good

end SGCrit.D8
