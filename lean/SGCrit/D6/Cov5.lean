import SGCrit.D6.C5a
import SGCrit.D6.C5b
import SGCrit.D6.C5c
import SGCrit.D6.C5d

/-! Coverage of the interlacing edges of `SG(16,5)` with `0 ∈ V` and all components of size at most two by the certificates, checked in the kernel. -/

namespace SGCrit.D6

/-- All certificates for `SG(16,5)`. -/
def C5 : List Cert := C5a ++ C5b ++ C5c ++ C5d

theorem C5_ok : certsOK VL5 7 C5 = true := by
  rw [C5, certsOK_append, certsOK_append, certsOK_append]
  simp only [C5a_ok, C5b_ok, C5c_ok, C5d_ok, Bool.and_self]

theorem cov5 : covAll 16 VL5 VL5 true false (certKeys C5) = true := by decide +kernel

end SGCrit.D6
