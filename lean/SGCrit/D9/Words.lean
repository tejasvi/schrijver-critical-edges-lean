import SGCrit.D9.C1
import SGCrit.D9.C2
import SGCrit.D9.C3
import SGCrit.D9.C4a
import SGCrit.D9.C4b
import SGCrit.D9.C4c
import SGCrit.D9.C4d
import SGCrit.D9.C4e
import SGCrit.D9.C4f
import SGCrit.D9.C5a
import SGCrit.D9.C5b
import SGCrit.D9.C5c
import SGCrit.D9.C5d
import SGCrit.D9.C5e
import SGCrit.D9.C5f
import SGCrit.D9.C5g
import SGCrit.D9.C5h
import SGCrit.D9.C5i
import SGCrit.D9.C5j
import SGCrit.D9.C5k
import SGCrit.D9.C5l
import SGCrit.D9.C5m
import SGCrit.D9.C5n
import SGCrit.D9.C6a
import SGCrit.D9.C6b
import SGCrit.D9.C6c
import SGCrit.D9.C6d
import SGCrit.D9.C7a
import SGCrit.D9.C7b
import SGCrit.D9.C8

/-! All certified words for `d = 9`. -/

namespace SGCrit.D9

open SGCrit.Shape

/-- The words of the certificates, one list for each module. -/
def certWords : List (List (List ℕ)) :=
  [C1.map Prod.fst, C2.map Prod.fst, C3.map Prod.fst, C4a.map Prod.fst, C4b.map Prod.fst, C4c.map Prod.fst, C4d.map Prod.fst,
  C4e.map Prod.fst, C4f.map Prod.fst, C5a.map Prod.fst, C5b.map Prod.fst, C5c.map Prod.fst, C5d.map Prod.fst, C5e.map Prod.fst,
  C5f.map Prod.fst, C5g.map Prod.fst, C5h.map Prod.fst, C5i.map Prod.fst, C5j.map Prod.fst, C5k.map Prod.fst, C5l.map Prod.fst,
  C5m.map Prod.fst, C5n.map Prod.fst, C6a.map Prod.fst, C6b.map Prod.fst, C6c.map Prod.fst, C6d.map Prod.fst, C7a.map Prod.fst,
  C7b.map Prod.fst, C8.map Prod.fst]

theorem certWords_good : ∀ l ∈ certWords, ∀ a ∈ l, Good 10 a := by
  intro l hl
  unfold certWords at hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C1_good
  · exact C2_good
  · exact C3_good
  · exact C4a_good
  · exact C4b_good
  · exact C4c_good
  · exact C4d_good
  · exact C4e_good
  · exact C4f_good
  · exact C5a_good
  · exact C5b_good
  · exact C5c_good
  · exact C5d_good
  · exact C5e_good
  · exact C5f_good
  · exact C5g_good
  · exact C5h_good
  · exact C5i_good
  · exact C5j_good
  · exact C5k_good
  · exact C5l_good
  · exact C5m_good
  · exact C5n_good
  · exact C6a_good
  · exact C6b_good
  · exact C6c_good
  · exact C6d_good
  · exact C7a_good
  · exact C7b_good
  · exact C8_good

end SGCrit.D9
