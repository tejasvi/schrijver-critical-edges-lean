import SGCrit.Shape.Cover
import SGCrit.Shape.Table

/-! The vertices of `SG(13,2)` as masks, and for every position the number whose binary digits say which vertices contain it. -/

namespace SGCrit.D9

open SGCrit.Shape

/-- The masks of the vertices of `SG(13,2)`. -/
def VL2 : List ℕ := cycSets 13 2

theorem VL2_complete : VertsComplete 13 2 VL2 := vertsComplete_cycSets (by norm_num)

/-- The incidence numbers of the positions `0, …, 12`. -/
def t2 : List ℕ := [
  0x1ff80000000000000,
  0x7fe00000000000,
  0x100001ff000000000,
  0x8040000ff0000000,
  0x402010000fe00000,
  0x20100808001f8000,
  0x1008040408007c00,
  0x8040202041003c0,
  0x402010102084038,
  0x201008081042206,
  0x100804040821121,
  0x80402020410894,
  0x20101020844b]

theorem t2_eq : t2 = table 13 VL2 := by
  rw [VL2, ← tabC_eq (n := 13) (by norm_num) 2]
  decide +kernel

/-- The number with the binary digit `1` for each of the 65 vertices. -/
def u2 : ℕ := 0x1ffffffffffffffff

theorem u2_eq : u2 = 2 ^ VL2.length - 1 := by
  rw [VL2, ← cntC_eq]
  decide +kernel

end SGCrit.D9
