import SGCrit.D7.Cov4a
import SGCrit.D7.Cov4b
import SGCrit.D7.Cov4c
import SGCrit.D7.Cov4d
import SGCrit.D7.Cov4e
import SGCrit.D7.Cov4f
import SGCrit.D7.Cov4g
import SGCrit.D7.Cov4h
import SGCrit.D7.Cov4i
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

/-! Coverage of the interlacing edges of `SG(15,4)` with `0 ∈ V` by the certificates up to rotation, checked in the kernel. -/

namespace SGCrit.D7

/-- All certificates for `SG(15,4)`. -/
def C4 : List Cert := C4aa ++ C4ab ++ C4ac ++ C4ad ++ C4ae ++ C4af ++ C4ag ++ C4ah ++ C4ai ++ C4aj ++ C4ak ++ C4al ++ C4am ++ C4an ++ C4ao ++ C4ap ++ C4aq ++ C4ar ++ C4as ++ C4at ++ C4au ++ C4av ++ C4aw ++ C4ax ++ C4ay ++ C4az ++ C4ba ++ C4bb ++ C4bc ++ C4bd ++ C4be ++ C4bf ++ C4bg ++ C4bh ++ C4bi ++ C4bj ++ C4bk ++ C4bl ++ C4bm ++ C4bn ++ C4bo ++ C4bp ++ C4bq

theorem C4_ok : certsOK VL4 8 C4 = true := by
  rw [C4, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append]
  simp only [C4aa_ok, C4ab_ok, C4ac_ok, C4ad_ok, C4ae_ok, C4af_ok, C4ag_ok, C4ah_ok, C4ai_ok, C4aj_ok, C4ak_ok, C4al_ok, C4am_ok, C4an_ok, C4ao_ok, C4ap_ok, C4aq_ok, C4ar_ok, C4as_ok, C4at_ok, C4au_ok, C4av_ok, C4aw_ok, C4ax_ok, C4ay_ok, C4az_ok, C4ba_ok, C4bb_ok, C4bc_ok, C4bd_ok, C4be_ok, C4bf_ok, C4bg_ok, C4bh_ok, C4bi_ok, C4bj_ok, C4bk_ok, C4bl_ok, C4bm_ok, C4bn_ok, C4bo_ok, C4bp_ok, C4bq_ok, Bool.and_self]

theorem cov4 : covAllR 15 VL4 VL4 false false (certKeys C4) = true := by
  show covAllR 15 (VL4a ++ VL4b ++ VL4c ++ VL4d ++ VL4e ++ VL4f ++ VL4g ++ VL4h ++ VL4i) VL4 false false (certKeys (C4aa ++ C4ab ++ C4ac ++ C4ad ++ C4ae ++ C4af ++ C4ag ++ C4ah ++ C4ai ++ C4aj ++ C4ak ++ C4al ++ C4am ++ C4an ++ C4ao ++ C4ap ++ C4aq ++ C4ar ++ C4as ++ C4at ++ C4au ++ C4av ++ C4aw ++ C4ax ++ C4ay ++ C4az ++ C4ba ++ C4bb ++ C4bc ++ C4bd ++ C4be ++ C4bf ++ C4bg ++ C4bh ++ C4bi ++ C4bj ++ C4bk ++ C4bl ++ C4bm ++ C4bn ++ C4bo ++ C4bp ++ C4bq)) = true
  rw [covAllR_append, covAllR_append, covAllR_append, covAllR_append, covAllR_append, covAllR_append, covAllR_append, covAllR_append, cov4a, cov4b, cov4c, cov4d, cov4e, cov4f, cov4g, cov4h, cov4i]
  rfl

end SGCrit.D7
