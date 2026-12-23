import SGCrit.D7.Cov5a
import SGCrit.D7.Cov5b
import SGCrit.D7.Cov5c
import SGCrit.D7.Cov5d
import SGCrit.D7.Cov5e
import SGCrit.D7.C5a
import SGCrit.D7.C5b
import SGCrit.D7.C5c
import SGCrit.D7.C5d
import SGCrit.D7.C5e
import SGCrit.D7.C5f

/-! Coverage of the interlacing edges of `SG(17,5)` with `0 ∈ V` and all components of size at most two by the certificates up to rotation, checked in the kernel. -/

namespace SGCrit.D7

/-- All certificates for `SG(17,5)`. -/
def C5 : List Cert := C5a ++ C5b ++ C5c ++ C5d ++ C5e ++ C5f

theorem C5_ok : certsOK VL5 8 C5 = true := by
  rw [C5, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append]
  simp only [C5a_ok, C5b_ok, C5c_ok, C5d_ok, C5e_ok, C5f_ok, Bool.and_self]

theorem cov5 : covAllR 17 VL5 VL5 true false (certKeys C5) = true := by
  show covAllR 17 (VL5a ++ VL5b ++ VL5c ++ VL5d ++ VL5e) VL5 true false (certKeys (C5a ++ C5b ++ C5c ++ C5d ++ C5e ++ C5f)) = true
  rw [covAllR_append, covAllR_append, covAllR_append, covAllR_append, cov5a, cov5b, cov5c, cov5d, cov5e]
  rfl

end SGCrit.D7
