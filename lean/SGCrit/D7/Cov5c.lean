import SGCrit.D7.C5a
import SGCrit.D7.C5b
import SGCrit.D7.C5c
import SGCrit.D7.C5d
import SGCrit.D7.C5e
import SGCrit.D7.C5f

/-! Coverage check for part c of the vertex list of `SG(17,5)`, checked in the kernel. -/

namespace SGCrit.D7

theorem cov5c : covAllR 17 VL5c VL5 true false (certKeys (C5a ++ C5b ++ C5c ++ C5d ++ C5e ++ C5f)) = true := by decide +kernel

end SGCrit.D7
