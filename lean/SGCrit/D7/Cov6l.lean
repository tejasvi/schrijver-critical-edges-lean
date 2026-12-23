import SGCrit.D7.C6a
import SGCrit.D7.C6b
import SGCrit.D7.C6c
import SGCrit.D7.C6d

/-! Coverage check for part l of the vertex list of `SG(19,6)`, checked in the kernel. -/

namespace SGCrit.D7

theorem cov6l : covAllR 19 VL6l VL6 true false (certKeys (C6a ++ C6b ++ C6c ++ C6d)) = true := by decide +kernel

end SGCrit.D7
