import SGCrit.D7.Cov6a
import SGCrit.D7.Cov6b
import SGCrit.D7.Cov6c
import SGCrit.D7.Cov6d
import SGCrit.D7.Cov6e
import SGCrit.D7.Cov6f
import SGCrit.D7.Cov6g
import SGCrit.D7.Cov6h
import SGCrit.D7.Cov6i
import SGCrit.D7.Cov6j
import SGCrit.D7.Cov6k
import SGCrit.D7.Cov6l
import SGCrit.D7.Cov6m
import SGCrit.D7.Cov6n
import SGCrit.D7.Cov6o
import SGCrit.D7.Cov6p
import SGCrit.D7.Cov6q
import SGCrit.D7.C6a
import SGCrit.D7.C6b
import SGCrit.D7.C6c
import SGCrit.D7.C6d

/-! Coverage of the interlacing edges of `SG(19,6)` with `0 ∈ V` and all components of size at most two by the certificates up to rotation, checked in the kernel. -/

namespace SGCrit.D7

/-- All certificates for `SG(19,6)`. -/
def C6 : List Cert := C6a ++ C6b ++ C6c ++ C6d

theorem C6_ok : certsOK VL6 8 C6 = true := by
  rw [C6, certsOK_append, certsOK_append, certsOK_append]
  simp only [C6a_ok, C6b_ok, C6c_ok, C6d_ok, Bool.and_self]

theorem cov6 : covAllR 19 VL6 VL6 true false (certKeys C6) = true := by
  show covAllR 19 (VL6a ++ VL6b ++ VL6c ++ VL6d ++ VL6e ++ VL6f ++ VL6g ++ VL6h ++ VL6i ++ VL6j ++ VL6k ++ VL6l ++ VL6m ++ VL6n ++ VL6o ++ VL6p ++ VL6q) VL6 true false (certKeys (C6a ++ C6b ++ C6c ++ C6d)) = true
  rw [covAllR_append, covAllR_append, covAllR_append, covAllR_append, covAllR_append, covAllR_append, covAllR_append, covAllR_append, covAllR_append, covAllR_append, covAllR_append, covAllR_append, covAllR_append, covAllR_append, covAllR_append, covAllR_append, cov6a, cov6b, cov6c, cov6d, cov6e, cov6f, cov6g, cov6h, cov6i, cov6j, cov6k, cov6l, cov6m, cov6n, cov6o, cov6p, cov6q]
  rfl

end SGCrit.D7
