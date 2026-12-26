import SGCrit.D9.V5

/-! Star colourings of `SG(19,5) - VW` with ten colours, checked in the kernel. -/

namespace SGCrit.D9

open SGCrit.Shape

/-- Certificates: the word of the edge, and for every colour the centre and the exceptions. -/
def C5n : List SCert := [
  ([0, 2, 1, 1, 1, 1, 1, 1, 2], [(18, []), (7, [151562, 148490]), (0, []), (5, []), (14, [135496, 69960, 132424, 66888, 69956, 66884, 65876, 69954, 66882, 69714, 65874, 69898, 67850, 66826, 69706, 67658, 66634, 131402, 65866, 4426, 1354]), (11, [147732, 147540, 131412]), (9, [36946]), (13, [66834, 66642]), (15, [148744, 135492, 132420, 135490, 132418, 131410, 135434, 132362, 135242, 132170]), (12, [148752, 148560, 132432, 66896, 148740, 148548, 148500, 82964, 132372, 66836, 34068, 17684, 66708, 33940, 132180, 66644, 33876, 17492, 1364, 148498, 82962, 69906, 132370, 132178, 1362])])]

theorem C5n_ok : C5n.all (scertOK t5 u5 19 5 10) = true := by decide +kernel

theorem C5n_good : ∀ a ∈ C5n.map Prod.fst, Good 10 a :=
  good_of_scerts VL5_complete t5_eq u5_eq C5n_ok

end SGCrit.D9
