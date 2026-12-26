import SGCrit.Shape.Cover
import SGCrit.Shape.Table

/-! The vertices of `SG(11,1)` as masks, and for every position the number whose binary digits say which vertices contain it. -/

namespace SGCrit.D9

open SGCrit.Shape

/-- The masks of the vertices of `SG(11,1)`. -/
def VL1 : List ℕ := cycSets 11 1

theorem VL1_complete : VertsComplete 11 1 VL1 := vertsComplete_cycSets (by norm_num)

/-- The incidence numbers of the positions `0, …, 10`. -/
def t1 : List ℕ := [
  0x400,
  0x200,
  0x100,
  0x80,
  0x40,
  0x20,
  0x10,
  0x8,
  0x4,
  0x2,
  0x1]

theorem t1_eq : t1 = table 11 VL1 := by
  rw [VL1, ← tabC_eq (n := 11) (by norm_num) 1]
  decide +kernel

/-- The number with the binary digit `1` for each of the 11 vertices. -/
def u1 : ℕ := 0x7ff

theorem u1_eq : u1 = 2 ^ VL1.length - 1 := by
  rw [VL1, ← cntC_eq]
  decide +kernel

end SGCrit.D9
