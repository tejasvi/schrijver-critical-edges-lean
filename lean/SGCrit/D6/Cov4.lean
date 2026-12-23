import SGCrit.D6.C4a
import SGCrit.D6.C4b
import SGCrit.D6.C4c
import SGCrit.D6.C4d
import SGCrit.D6.C4e
import SGCrit.D6.C4f
import SGCrit.D6.C4g
import SGCrit.D6.C4h
import SGCrit.D6.C4i
import SGCrit.D6.C4j
import SGCrit.D6.C4k
import SGCrit.D6.C4l
import SGCrit.D6.C4m
import SGCrit.D6.C4n
import SGCrit.D6.C4o
import SGCrit.D6.C4p

/-! Coverage of the interlacing edges of `SG(14,4)` with `0 ∈ V` by the certificates up to rotation, checked in the kernel. -/

namespace SGCrit.D6

/-- All certificates for `SG(14,4)`. -/
def C4 : List Cert := C4a ++ C4b ++ C4c ++ C4d ++ C4e ++ C4f ++ C4g ++ C4h ++ C4i ++ C4j ++ C4k ++ C4l ++ C4m ++ C4n ++ C4o ++ C4p

theorem C4_ok : certsOK VL4 7 C4 = true := by
  rw [C4, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append]
  simp only [C4a_ok, C4b_ok, C4c_ok, C4d_ok, C4e_ok, C4f_ok, C4g_ok, C4h_ok, C4i_ok, C4j_ok, C4k_ok, C4l_ok, C4m_ok, C4n_ok, C4o_ok, C4p_ok, Bool.and_self]

theorem cov4 : covAllR 14 VL4 VL4 false false (certKeys C4) = true := by decide +kernel

end SGCrit.D6
