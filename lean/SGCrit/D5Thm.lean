import SGCrit.D5.Cov

/-!
# Theorem 1.4 of the note (version 4) for `d = 5`

For every `k ≥ 3` and every interlacing edge `VW` of `SG(2k+5,k)`, the graph `SG(2k+5,k) - VW` has a proper
colouring with `6` colours (`d5_colouring`, with no named input). The proof is Corollary 7.3 (`corL`) with `K = 3`:
the interlacing edges of `SG(11,3)` and the interlacing edges with no three cyclically consecutive positions in
`V ∪ W` of `SG(13,4)` are covered by colouring certificates checked in the kernel, and those of `SG(15,5)` have a
regular end (Theorem 1.1); for `k ≥ 6` there are no such edges. With the Borsuk graph bound as the only named input,
an edge of `SG(2k+5,k)` with `k ≥ 3` is critical if and only if it is interlacing (`d5_critical_iff`).
-/

namespace SGCrit

theorem d5_certs3 : certsOK D5.VL3 6 D5.C3 = true := by
  rw [D5.C3, certsOK_append, certsOK_append, certsOK_append, certsOK_append, certsOK_append,
    D5.C3a_ok, D5.C3b_ok, D5.C3c_ok, D5.C3d_ok, D5.C3e_ok, D5.C3f_ok]
  rfl

theorem d5_certs4 : certsOK D5.VL4 6 D5.C4 = true := by
  rw [D5.C4, certsOK_append, D5.C4a_ok, D5.C4b_ok]
  rfl

theorem d5_base : ∀ n, n = 2 * 3 + 5 → ∀ V W : SGVert n 3, (SG n 3).Adj V W → Interlacing V.1 W.1 →
    ((SG n 3).deleteEdges {s(V, W)}).Colorable (5 + 1) := by
  intro n hn V W hadj hil
  norm_num at hn
  subst hn
  exact colorable_of_covAll_rot D5.VL3_complete D5.cov3 d5_certs3 (by intro h; cases h) V W hadj hil
    (by intro h; cases h)

theorem d5_small : ∀ k, 3 < k → ∀ n, n = 2 * k + 5 → ∀ V W : SGVert n k, (SG n k).Adj V W →
    Interlacing V.1 W.1 → ¬ HasThree V.1 W.1 → ((SG n k).deleteEdges {s(V, W)}).Colorable (5 + 1) := by
  intro k hk n hn V W hadj hil h3
  have hle := three_mul_le_of_not_hasThree V W hadj.2 h3
  have hk5 : k ≤ 5 := by omega
  interval_cases k
  · norm_num at hn
    subst hn
    exact colorable_of_covAll_rot D5.VL4_complete D5.cov4 d5_certs4 (by intro h; cases h) V W hadj hil
      (fun _ => h3)
  · norm_num at hn
    subst hn
    exact colorable_of_covAll_rot D5.VL5_complete D5.cov5 rfl (fun _ => rfl) V W hadj hil (fun _ => h3)

/-- Theorem 1.4, `d = 5`, colouring part (the "if" direction), for `k ≥ 3` (with no named input). -/
theorem d5_colouring (k : ℕ) (hk : 3 ≤ k) (V W : SGVert (2 * k + 5) k) (hadj : (SG (2 * k + 5) k).Adj V W)
    (hil : Interlacing V.1 W.1) : ((SG (2 * k + 5) k).deleteEdges {s(V, W)}).Colorable 6 :=
  corL 5 3 (by norm_num) (by norm_num) d5_base d5_small k hk (2 * k + 5) rfl V W hadj hil

/-- Theorem 1.4, `d = 5`, with the Borsuk graph bound as the only named input: for `k ≥ 3`, an edge of `SG(2k+5,k)`
is critical if and only if it is interlacing. -/
theorem d5_critical_iff (hBU : BorsukGraphBound) (k : ℕ) (hk : 3 ≤ k) (V W : SGVert (2 * k + 5) k)
    (hadj : (SG (2 * k + 5) k).Adj V W) : IsCriticalEdge (SG (2 * k + 5) k) s(V, W) ↔ Interlacing V.1 W.1 := by
  constructor
  · intro hcrit
    by_contra hnot
    exact ST20_BU hBU (2 * k + 5) k V W hadj hnot hcrit
  · intro hil
    have hcol := d5_colouring k hk V W hadj hil
    have hLS := schrijver_BU hBU (2 * k + 5) k (by omega) (by omega)
    have hLS' : ¬ (SG (2 * k + 5) k).Colorable 6 := by
      have e : 2 * k + 5 - 2 * k + 1 = 6 := by omega
      unfold premise_LS at hLS
      rw [e] at hLS
      exact hLS
    unfold IsCriticalEdge
    have h1 : ((SG (2 * k + 5) k).deleteEdges {s(V, W)}).chromaticNumber ≤ ((6 : ℕ) : ℕ∞) :=
      hcol.chromaticNumber_le
    have h2 : ¬ (SG (2 * k + 5) k).chromaticNumber ≤ ((6 : ℕ) : ℕ∞) := fun h =>
      hLS' (SimpleGraph.chromaticNumber_le_iff_colorable.mp h)
    exact lt_of_le_of_lt h1 (not_le.mp h2)

end SGCrit
