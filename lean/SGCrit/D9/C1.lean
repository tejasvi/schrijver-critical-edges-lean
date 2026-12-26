import SGCrit.D9.V1

/-! Star colourings of `SG(11,1) - VW` with ten colours, checked in the kernel. -/

namespace SGCrit.D9

open SGCrit.Shape

/-- Certificates: the word of the edge, and for every colour the centre and the exceptions. -/
def C1 : List SCert := [
  ([0, 0, 0, 0, 0, 0, 0, 0, 2], [(0, []), (1, []), (2, []), (3, []), (4, []), (5, []), (6, []), (7, []), (8, [512, 256]), (10, [])]),
  ([0, 0, 0, 0, 0, 0, 0, 1, 1], [(0, []), (1, []), (2, []), (3, []), (4, []), (5, []), (6, []), (8, []), (7, [512, 128]), (10, [])]),
  ([0, 0, 0, 0, 0, 0, 1, 0, 1], [(0, []), (1, []), (2, []), (3, []), (4, []), (5, []), (7, []), (8, []), (6, [512, 64]), (10, [])]),
  ([0, 0, 0, 0, 0, 1, 0, 0, 1], [(0, []), (1, []), (2, []), (3, []), (4, []), (6, []), (7, []), (8, []), (5, [512, 32]), (10, [])]),
  ([0, 0, 0, 0, 1, 0, 0, 0, 1], [(0, []), (1, []), (2, []), (3, []), (5, []), (6, []), (7, []), (8, []), (4, [512, 16]), (10, [])])]

theorem C1_ok : C1.all (scertOK t1 u1 11 1 10) = true := by decide +kernel

theorem C1_good : ∀ a ∈ C1.map Prod.fst, Good 10 a :=
  good_of_scerts VL1_complete t1_eq u1_eq C1_ok

end SGCrit.D9
