import SGCrit.D6.Cov4
import SGCrit.D6.Cov5
import SGCrit.SmallReg
import SGCrit.Thm14

/-!
# Theorem 1.4 of the note (version 4) for `d = 6`

For every `k ≥ 4` and every interlacing edge `VW` of `SG(2k+6,k)`, the graph `SG(2k+6,k) - VW` has a proper
colouring with `7` colours (`d6_colouring`, with no named input). The proof is Corollary 7.3 (`corL`) with `K = 4`:
the interlacing edges of `SG(14,4)` are covered up to rotation by colouring certificates checked in the kernel, and
so are the interlacing edges of `SG(16,5)` all of whose components have at most two elements; at `k = 6 = d` such
edges have a regular end (`isRegular_of_noThree_eq`), so Theorem 1.1 applies; for `k ≥ 7` there are none.
-/

namespace SGCrit

theorem d6_base : ∀ n, n = 2 * 4 + 6 → ∀ V W : SGVert n 4, (SG n 4).Adj V W → Interlacing V.1 W.1 →
    ((SG n 4).deleteEdges {s(V, W)}).Colorable (6 + 1) := by
  intro n hn V W hadj hil
  norm_num at hn
  subst hn
  exact colorable_of_covAllR_rot D6.VL4_complete D6.cov4 D6.C4_ok (by intro h; cases h) V W hadj hil
    (by intro h; cases h)

theorem d6_small : ∀ k, 4 < k → ∀ n, n = 2 * k + 6 → ∀ V W : SGVert n k, (SG n k).Adj V W →
    Interlacing V.1 W.1 → ¬ HasThree V.1 W.1 → ((SG n k).deleteEdges {s(V, W)}).Colorable (6 + 1) := by
  intro k hk n hn V W hadj hil h3
  have hle := three_mul_le_of_not_hasThree V W hadj.2 h3
  have hk6 : k ≤ 6 := by omega
  interval_cases k
  · norm_num at hn
    subst hn
    exact colorable_of_covAll_rot D6.VL5_complete D6.cov5 D6.C5_ok (by intro h; cases h) V W hadj hil
      (fun _ => h3)
  · have hreg := isRegular_of_noThree_eq V W hadj.2 hil h3 (by omega) (by omega)
    have := colouring n 6 V W hreg hadj
    rwa [show n - 2 * 6 + 1 = 6 + 1 by omega] at this

/-- Theorem 1.4, `d = 6`, colouring part (the "if" direction), for `k ≥ 4` (with no named input). -/
theorem d6_colouring (k : ℕ) (hk : 4 ≤ k) (V W : SGVert (2 * k + 6) k) (hadj : (SG (2 * k + 6) k).Adj V W)
    (hil : Interlacing V.1 W.1) : ((SG (2 * k + 6) k).deleteEdges {s(V, W)}).Colorable 7 :=
  corL 6 4 (by norm_num) (by norm_num) d6_base d6_small k hk (2 * k + 6) rfl V W hadj hil

/-- Theorem 1.4, `d = 6`, colouring part (the "if" direction; with no named input). -/
theorem thm14_colouring_6 : stmt_thm14_colouring 6 :=
  fun k hk V W hadj hil => d6_colouring k (by omega) V W hadj hil

/-- Theorem 1.4, `d = 6`, with the Borsuk graph bound as the only named input. -/
theorem thm14_BU_6 : stmt_thm14_BU 6 := thm14_BU_of_colouring thm14_colouring_6

end SGCrit
