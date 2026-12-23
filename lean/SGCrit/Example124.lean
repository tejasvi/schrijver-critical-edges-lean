import SGCrit.Lemma62Gen
import SGCrit.FromBU

/-!
# The example in `SG(12,4)` of Section 9 of the note, version 4 (Section 7 of version 3)

`example124 : stmt_example124` and `example124_critical : stmt_example124_critical`. The finite facts are checked by
kernel computation (`decide +kernel`); the vertices `U` of the blocking claim are those listed in the note; the
colouring with `5` colours and the criticality come from Lemma 6.2 in general position with `a = 5`, `b = 11` (in Lean
`a = 4`, `b = 10`).
-/

namespace SGCrit

/-- The hypotheses of Lemma 6.2 for the example, with `a = 5`, `b = 11` (in Lean `4` and `10`). -/
theorem example124_D (x : Fin 12) :
    x ∉ ex124V.1 ∪ ex124W.1 ↔ (x = (4 : Fin 12) ∨ x = cycSucc (4 : Fin 12) ∨ x = (10 : Fin 12) ∨
      x = cycSucc (10 : Fin 12)) := by
  revert x
  decide +kernel

theorem example124_adj : (SG 12 4).Adj ex124V ex124W := by
  show ex124V ≠ ex124W ∧ Disjoint ex124V.1 ex124W.1
  decide +kernel

/-- The elements of `V ∪ W` in increasing order; they alternate between `V` and `W`. -/
def ex124seq : Fin (2 * 4) → Fin 12 := ![0, 1, 2, 3, 6, 7, 8, 9]

theorem example124_int : Interlacing ex124V.1 ex124W.1 := by
  have hmono : ∀ i j : Fin (2 * 4), i < j → ex124seq i < ex124seq j := by
    decide +kernel
  have ha : StrictMono ex124seq := fun i j h => hmono i j h
  have hX : ∀ x, x ∈ ex124V.1 ↔ ∃ t : Fin (2 * 4), t.val % 2 = 0 ∧ ex124seq t = x := by
    decide +kernel
  have hY : ∀ y, y ∈ ex124W.1 ↔ ∃ t : Fin (2 * 4), t.val % 2 ≠ 0 ∧ ex124seq t = y := by
    decide +kernel
  have hY' : ∀ y, y ∈ ex124W.1 ↔ ∃ t : Fin (2 * 4), t.val % 2 = 1 ∧ ex124seq t = y := by
    decide +kernel
  have hX' : ∀ x, x ∈ ex124V.1 ↔ ∃ t : Fin (2 * 4), t.val % 2 ≠ 1 ∧ ex124seq t = x := by
    decide +kernel
  exact ⟨interlacing_of_alt (k := 4) ex124seq ha 0 (by norm_num) _ _ hX hY,
    interlacing_of_alt (k := 4) ex124seq ha 1 (by norm_num) _ _ hY' hX'⟩

/-- The example in `SG(12,4)` of Section 9 of the note, version 4, with no named input. -/
theorem example124 : stmt_example124 := by
  refine ⟨example124_adj, example124_int, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold IsRegular
    decide +kernel
  · unfold IsRegular
    decide +kernel
  · decide +kernel
  · unfold IsSpecialPair CycIndep
    decide +kernel
  · -- the only special edges are `{V, W}` and `{X, Y}`
    intro X' Y' hsp
    obtain ⟨hX, hY, hd, hcX, hcY, hiX, hiY⟩ := hsp
    have hcVW : (ex124V.1 ∪ ex124W.1).card = 8 := by decide +kernel
    have hY' : Y' = (ex124V.1 ∪ ex124W.1) \ X' := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        exact Finset.mem_sdiff.mpr ⟨hY hy, fun h => Finset.disjoint_left.mp hd h hy⟩
      · have h1 := Finset.card_sdiff_of_subset hX
        rw [hcVW, hcX] at h1
        omega
    have hmem : X' ∈ (ex124V.1 ∪ ex124W.1).powersetCard 4 := Finset.mem_powersetCard.mpr ⟨hX, hcX⟩
    have key : ∀ S ∈ (ex124V.1 ∪ ex124W.1).powersetCard 4, CycIndep S →
        CycIndep ((ex124V.1 ∪ ex124W.1) \ S) →
        (S = ex124V.1 ∧ (ex124V.1 ∪ ex124W.1) \ S = ex124W.1) ∨
        (S = ex124W.1 ∧ (ex124V.1 ∪ ex124W.1) \ S = ex124V.1) ∨
        (S = ex124X ∧ (ex124V.1 ∪ ex124W.1) \ S = ex124Y) ∨
        (S = ex124Y ∧ (ex124V.1 ∪ ex124W.1) \ S = ex124X) := by
      unfold CycIndep
      decide +kernel
    rw [hY'] at hiY ⊢
    exact key X' hmem hiX hiY
  · -- the vertices `U` listed in the note
    rintro Z (rfl | rfl) c hc
    · have hc' : c = 4 ∨ c = 5 ∨ c = 10 ∨ c = 11 := by
        revert c
        decide +kernel
      rcases hc' with rfl | rfl | rfl | rfl
      · exact ⟨⟨{1, 4, 6, 8}, by decide +kernel, by unfold CycIndep; decide +kernel⟩, by decide +kernel,
          by decide +kernel⟩
      · exact ⟨⟨{1, 3, 5, 8}, by decide +kernel, by unfold CycIndep; decide +kernel⟩, by decide +kernel,
          by decide +kernel⟩
      · exact ⟨⟨{1, 3, 6, 10}, by decide +kernel, by unfold CycIndep; decide +kernel⟩, by decide +kernel,
          by decide +kernel⟩
      · exact ⟨⟨{1, 3, 6, 11}, by decide +kernel, by unfold CycIndep; decide +kernel⟩, by decide +kernel,
          by decide +kernel⟩
    · have hc' : c = 4 ∨ c = 5 ∨ c = 10 ∨ c = 11 := by
        revert c
        decide +kernel
      rcases hc' with rfl | rfl | rfl | rfl
      · exact ⟨⟨{0, 2, 4, 7}, by decide +kernel, by unfold CycIndep; decide +kernel⟩, by decide +kernel,
          by decide +kernel⟩
      · exact ⟨⟨{0, 2, 5, 7}, by decide +kernel, by unfold CycIndep; decide +kernel⟩, by decide +kernel,
          by decide +kernel⟩
      · exact ⟨⟨{0, 2, 7, 10}, by decide +kernel, by unfold CycIndep; decide +kernel⟩, by decide +kernel,
          by decide +kernel⟩
      · exact ⟨⟨{2, 7, 9, 11}, by decide +kernel, by unfold CycIndep; decide +kernel⟩, by decide +kernel,
          by decide +kernel⟩
  · -- Lemma 6.2 in general position with `a = 5`, `b = 11`
    exact lemma62_general 4 ex124V ex124W (4 : Fin 12) (10 : Fin 12) example124_adj example124_int example124_D
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The example in `SG(12,4)`: under the Borsuk graph bound, the edge `VW` is critical. -/
theorem example124_critical : stmt_example124_critical := by
  intro hBU
  have hLS : premise_LS 12 4 := schrijver_BU hBU 12 4 (by norm_num) (by norm_num)
  exact lemma62_general_critical 4 ex124V ex124W (4 : Fin 12) (10 : Fin 12) hLS example124_adj example124_int
    example124_D
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end SGCrit
