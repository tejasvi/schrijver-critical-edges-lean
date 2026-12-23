import SGCrit.SpecD
import SGCrit.D5Thm

/-!
# Corollary 7.3 and Theorem 1.4 of the note (version 4): proofs (`cor73`, transfer to criticality, `d = 5`)

`cor73 : stmt_cor73` is Corollary 7.3 in colouring form (from `corL`). `thm14_BU_of_colouring` turns the colouring
part of Theorem 1.4 (the "if" direction) for one `d` into the criticality statement, with the Borsuk graph bound
as the only named input: the lower bound `χ(SG(n,k)) ≥ n - 2k + 2` (`schrijver_BU`) makes the colourings critical,
and [ST20, Theorem 20] (`ST20_BU`) gives the converse. For `d = 5`: `thm14_colouring_5` and `thm14_BU_5`; for
`d = 6` and `d = 7`: `SGCrit.D6Thm` and `SGCrit.D7Thm`. `allCompSmall_iff` relates the condition of `stmt_cor73` to
`HasThree`, used by `corL`.
-/

namespace SGCrit

theorem allCompSmall_iff {n : ℕ} (V W : Finset (Fin n)) : AllCompSmall V W ↔ ¬ HasThree V W :=
  ⟨fun h ⟨x, hx⟩ => h x hx, fun h x hx => h ⟨x, hx⟩⟩

theorem cor73 : stmt_cor73 := by
  intro d K hd hK hbase hsmall k hk V W hadj hil
  refine corL d K hd hK (fun n hn => ?_) (fun k' hk' n hn V' W' hadj' hil' h3 => ?_) k hk (2 * k + d) rfl V W hadj hil
  · subst hn; exact hbase
  · subst hn; exact hsmall k' hk' V' W' hadj' hil' (fun x hx => h3 ⟨x, hx⟩)

theorem thm14_BU_of_colouring {d : ℕ} (h : stmt_thm14_colouring d) : stmt_thm14_BU d := by
  intro hBU k hk V W hadj
  constructor
  · intro hcrit
    by_contra hnot
    exact ST20_BU hBU (2 * k + d) k V W hadj hnot hcrit
  · intro hil
    have hcol := h k hk V W hadj hil
    have hk1 : 1 ≤ k := card_pos_of_adj hadj
    have hLS := schrijver_BU hBU (2 * k + d) k hk1 (by omega)
    have hLS' : ¬ (SG (2 * k + d) k).Colorable (d + 1) := by
      have e : 2 * k + d - 2 * k + 1 = d + 1 := by omega
      unfold premise_LS at hLS
      rw [e] at hLS
      exact hLS
    unfold IsCriticalEdge
    have h1 : ((SG (2 * k + d) k).deleteEdges {s(V, W)}).chromaticNumber ≤ ((d + 1 : ℕ) : ℕ∞) :=
      hcol.chromaticNumber_le
    have h2 : ¬ (SG (2 * k + d) k).chromaticNumber ≤ ((d + 1 : ℕ) : ℕ∞) := fun h' =>
      hLS' (SimpleGraph.chromaticNumber_le_iff_colorable.mp h')
    exact lt_of_le_of_lt h1 (not_le.mp h2)

/-- Theorem 1.4, `d = 5`, colouring part (the "if" direction; with no named input). -/
theorem thm14_colouring_5 : stmt_thm14_colouring 5 :=
  fun k hk V W hadj hil => d5_colouring k (by omega) V W hadj hil

/-- Theorem 1.4, `d = 5`, with the Borsuk graph bound as the only named input. -/
theorem thm14_BU_5 : stmt_thm14_BU 5 := thm14_BU_of_colouring thm14_colouring_5

end SGCrit
