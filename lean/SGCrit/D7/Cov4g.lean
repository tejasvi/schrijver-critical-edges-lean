import SGCrit.D7.C4aa
import SGCrit.D7.C4ab
import SGCrit.D7.C4ac
import SGCrit.D7.C4ad
import SGCrit.D7.C4ae
import SGCrit.D7.C4af
import SGCrit.D7.C4ag
import SGCrit.D7.C4ah
import SGCrit.D7.C4ai
import SGCrit.D7.C4aj
import SGCrit.D7.C4ak
import SGCrit.D7.C4al
import SGCrit.D7.C4am
import SGCrit.D7.C4an
import SGCrit.D7.C4ao
import SGCrit.D7.C4ap
import SGCrit.D7.C4aq
import SGCrit.D7.C4ar
import SGCrit.D7.C4as
import SGCrit.D7.C4at
import SGCrit.D7.C4au
import SGCrit.D7.C4av
import SGCrit.D7.C4aw
import SGCrit.D7.C4ax
import SGCrit.D7.C4ay
import SGCrit.D7.C4az
import SGCrit.D7.C4ba
import SGCrit.D7.C4bb
import SGCrit.D7.C4bc
import SGCrit.D7.C4bd
import SGCrit.D7.C4be
import SGCrit.D7.C4bf
import SGCrit.D7.C4bg
import SGCrit.D7.C4bh
import SGCrit.D7.C4bi
import SGCrit.D7.C4bj
import SGCrit.D7.C4bk
import SGCrit.D7.C4bl
import SGCrit.D7.C4bm
import SGCrit.D7.C4bn
import SGCrit.D7.C4bo
import SGCrit.D7.C4bp
import SGCrit.D7.C4bq

/-! Coverage check for part g of the vertex list of `SG(15,4)`, checked in the kernel. -/

namespace SGCrit.D7

theorem cov4g : covAllR 15 VL4g VL4 false false (certKeys (C4aa ++ C4ab ++ C4ac ++ C4ad ++ C4ae ++ C4af ++ C4ag ++ C4ah ++ C4ai ++ C4aj ++ C4ak ++ C4al ++ C4am ++ C4an ++ C4ao ++ C4ap ++ C4aq ++ C4ar ++ C4as ++ C4at ++ C4au ++ C4av ++ C4aw ++ C4ax ++ C4ay ++ C4az ++ C4ba ++ C4bb ++ C4bc ++ C4bd ++ C4be ++ C4bf ++ C4bg ++ C4bh ++ C4bi ++ C4bj ++ C4bk ++ C4bl ++ C4bm ++ C4bn ++ C4bo ++ C4bp ++ C4bq)) = true := by decide +kernel

end SGCrit.D7
