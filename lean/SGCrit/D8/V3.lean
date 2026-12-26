import SGCrit.Shape.Cover

/-! The vertices of `SG(14,3)` as masks, and for every position the number whose binary digits say which vertices contain it. -/

namespace SGCrit.D8

open SGCrit.Shape

/-- The masks of the vertices of `SG(14,3)`. -/
def VL3 : List ℕ := cycSets 14 3

theorem VL3_complete : VertsComplete 14 3 VL3 := vertsComplete_cycSets (by norm_num)

/-- The incidence numbers of the positions `0, …, 13`. -/
def t3 : List ℕ := [
  0x3ffffffffffe00000000000000000000000000000000000000000,
  0x1fffffffffff000000000000000000000000000000,
  0x3fe00000000000000000000fffffffff000000000000000000000,
  0x1fe0000001ff000000000000000000fffffff00000000000000,
  0x20001fc0000000ff0000000ff00000000000000fffff800000000,
  0x1010003f00010000fe0000000fe00000fe00000000007fff00000,
  0x8081000f800808001f80008001f800001f8000fc0000000ffc00,
  0x4040820078040408007c00408007c008007c0003e007c00003f0,
  0x20204108070202041003c02041003c041003c0801e003c0f000e,
  0x1010208440c1010208403810208403820840384201c40380e381,
  0x80810422420808104220608104220610422062110322068186c,
  0x404082112804040821121040821121082112110890912148613,
  0x20204108960202041089402041089404108940844a089425148,
  0x101020844b01020844b020844b04225844b12cb7]

theorem t3_eq : t3 = table 14 VL3 := by decide +kernel

/-- The number with the binary digit `1` for each of the 210 vertices. -/
def u3 : ℕ := 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffff

theorem u3_eq : u3 = 2 ^ VL3.length - 1 := by decide +kernel

end SGCrit.D8
