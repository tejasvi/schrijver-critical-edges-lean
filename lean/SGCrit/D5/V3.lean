import SGCrit.Thresh
import SGCrit.Gen

/-! Vertex list of `SG(11,3)` (masks): the list `cycSets`, which contains every vertex (`vertsComplete_cycSets`). -/

namespace SGCrit.D5

/-- The masks of the vertices of `SG(11,3)`. -/
def VL3 : List ℕ := [1344, 1312, 1184, 672, 1296, 1168, 656, 1104, 592, 336, 1288, 1160, 648, 1096, 584, 328, 1064, 552, 296, 168, 1284, 1156, 644, 1092, 580, 324, 1060, 548, 292, 164, 1044, 532, 276, 148, 84, 1282, 1154, 642, 1090, 578, 322, 1058, 546, 290, 162, 1042, 530, 274, 146, 82, 1034, 522, 266, 138, 74, 42, 641, 577, 321, 545, 289, 161, 529, 273, 145, 81, 521, 265, 137, 73, 41, 517, 261, 133, 69, 37, 21]

theorem VL3_eq : VL3 = cycSets 11 3 := by decide +kernel

theorem VL3_complete : VertsComplete 11 3 VL3 := by
  rw [VL3_eq]; exact vertsComplete_cycSets (by norm_num)

end SGCrit.D5
