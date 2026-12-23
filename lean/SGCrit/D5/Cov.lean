import SGCrit.D5.C3a
import SGCrit.D5.C3b
import SGCrit.D5.C3c
import SGCrit.D5.C3d
import SGCrit.D5.C3e
import SGCrit.D5.C3f
import SGCrit.D5.C4a
import SGCrit.D5.C4b
import SGCrit.D5.V5

/-! Coverage of the interlacing edges with `0 ∈ V` by the certificates, checked in the kernel. -/

namespace SGCrit.D5

/-- All certificates for `SG(11,3)`. -/
def C3 : List Cert := C3a ++ C3b ++ C3c ++ C3d ++ C3e ++ C3f

/-- All certificates for `SG(13,4)`. -/
def C4 : List Cert := C4a ++ C4b

theorem cov3 : covAll 11 VL3 VL3 false false (certKeys C3) = true := by decide +kernel

theorem cov4 : covAll 13 VL4 VL4 true false (certKeys C4) = true := by decide +kernel

theorem cov5 : covAll 15 VL5 VL5 true true (certKeys []) = true := by decide +kernel

end SGCrit.D5
