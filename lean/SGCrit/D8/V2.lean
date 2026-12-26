import SGCrit.Shape.Cover

/-! The vertices of `SG(12,2)` as masks, and for every position the number whose binary digits say which vertices contain it. -/

namespace SGCrit.D8

open SGCrit.Shape

/-- The masks of the vertices of `SG(12,2)`. -/
def VL2 : List ℕ := cycSets 12 2

theorem VL2_complete : VertsComplete 12 2 VL2 := vertsComplete_cycSets (by norm_num)

/-- The incidence numbers of the positions `0, …, 11`. -/
def t2 : List ℕ := [
  0x3fe00000000000,
  0x1ff000000000,
  0x20000ff0000000,
  0x1010000fe00000,
  0x80808001f8000,
  0x4040408007c00,
  0x20202041003c0,
  0x1010102084038,
  0x808081042206,
  0x404040821121,
  0x202020410894,
  0x101020844b]

theorem t2_eq : t2 = table 12 VL2 := by decide +kernel

/-- The number with the binary digit `1` for each of the 54 vertices. -/
def u2 : ℕ := 0x3fffffffffffff

theorem u2_eq : u2 = 2 ^ VL2.length - 1 := by decide +kernel

end SGCrit.D8
