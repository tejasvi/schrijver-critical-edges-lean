import SGCrit.D7.Cov4
import SGCrit.D7.Cov5
import SGCrit.D7.Cov6
import SGCrit.SmallReg
import SGCrit.Thm14

/-!
# Theorem 1.4 of the note (version 4) for `d = 7`

For every `k ≥ 4` and every interlacing edge `VW` of `SG(2k+7,k)`, the graph `SG(2k+7,k) - VW` has a proper
colouring with `8` colours (`d7_colouring`, with no named input). The proof is Corollary 7.3 (`corL`) with `K = 4`:
the interlacing edges of `SG(15,4)`, and the interlacing edges all of whose components have at most two elements of
`SG(17,5)` and `SG(19,6)`, are covered up to rotation by colouring certificates checked in the kernel; at `k = 7 = d`
such edges have a regular end (`isRegular_of_noThree_eq`), so Theorem 1.1 applies; for `k ≥ 8` there are none.
-/

namespace SGCrit

theorem d7_base : ∀ n, n = 2 * 4 + 7 → ∀ V W : SGVert n 4, (SG n 4).Adj V W → Interlacing V.1 W.1 →
    ((SG n 4).deleteEdges {s(V, W)}).Colorable (7 + 1) := by
  intro n hn V W hadj hil
  norm_num at hn
  subst hn
  exact colorable_of_covAllR_rot D7.VL4_complete D7.cov4 D7.C4_ok (by intro h; cases h) V W hadj hil
    (by intro h; cases h)

theorem d7_small : ∀ k, 4 < k → ∀ n, n = 2 * k + 7 → ∀ V W : SGVert n k, (SG n k).Adj V W →
    Interlacing V.1 W.1 → ¬ HasThree V.1 W.1 → ((SG n k).deleteEdges {s(V, W)}).Colorable (7 + 1) := by
  intro k hk n hn V W hadj hil h3
  have hle := three_mul_le_of_not_hasThree V W hadj.2 h3
  have hk7 : k ≤ 7 := by omega
  interval_cases k
  · norm_num at hn
    subst hn
    exact colorable_of_covAllR_rot D7.VL5_complete D7.cov5 D7.C5_ok (by intro h; cases h) V W hadj hil
      (fun _ => h3)
  · norm_num at hn
    subst hn
    exact colorable_of_covAllR_rot D7.VL6_complete D7.cov6 D7.C6_ok (by intro h; cases h) V W hadj hil
      (fun _ => h3)
  · have hreg := isRegular_of_noThree_eq V W hadj.2 hil h3 (by omega) (by omega)
    have := colouring n 7 V W hreg hadj
    rwa [show n - 2 * 7 + 1 = 7 + 1 by omega] at this

/-- Theorem 1.4, `d = 7`, colouring part (the "if" direction), for `k ≥ 4` (with no named input). -/
theorem d7_colouring (k : ℕ) (hk : 4 ≤ k) (V W : SGVert (2 * k + 7) k) (hadj : (SG (2 * k + 7) k).Adj V W)
    (hil : Interlacing V.1 W.1) : ((SG (2 * k + 7) k).deleteEdges {s(V, W)}).Colorable 8 :=
  corL 7 4 (by norm_num) (by norm_num) d7_base d7_small k hk (2 * k + 7) rfl V W hadj hil

/-- Theorem 1.4, `d = 7`, colouring part (the "if" direction; with no named input). -/
theorem thm14_colouring_7 : stmt_thm14_colouring 7 :=
  fun k hk V W hadj hil => d7_colouring k (by omega) V W hadj hil

/-- Theorem 1.4, `d = 7`, with the Borsuk graph bound as the only named input. -/
theorem thm14_BU_7 : stmt_thm14_BU 7 := thm14_BU_of_colouring thm14_colouring_7

end SGCrit
