import SGCrit.Spec5
import SGCrit.Lemma62
import SGCrit.Arc

/-!
# Lemma 6.2 in general position

`lemma62_general : stmt_lemma62_general` and `lemma62_general_critical : stmt_lemma62_general_critical`, from the
rotated form `lemma62` (`SGCrit/Lemma62.lean`): the rotation by `n - a` moves the run `{a, a+1}` to `{0, 1}`,
preserves interlacing and the cyclic distances `fwd`, and colourings pull back along it (`colorable_of_rot`). (Not to
be confused with `SGCrit.lemma62_gen` of `SGCrit/Lemma62.lean`, the rotated form with `n = 2k + 4` as a hypothesis.)
-/

namespace SGCrit

/-- Lemma 6.2 in general position, colouring part (with no named input). -/
theorem lemma62_general : stmt_lemma62_general := by
  intro k V W a b hadj hint hD h1 h2 h3 h4
  have hn : 4 ≤ 2 * k + 4 := by omega
  -- the four elements of `D` are distinct, since `D` has `n - 2k = 4` elements
  have hcardD : (Finset.univ.filter (fun x : Fin (2 * k + 4) => x ∉ V.1 ∪ W.1)).card = 4 := by
    have e := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * k + 4))))
      (fun x => x ∈ V.1 ∪ W.1)
    have e2 : (Finset.univ.filter (fun x : Fin (2 * k + 4) => x ∈ V.1 ∪ W.1)) = V.1 ∪ W.1 := by
      ext x
      simp
    rw [e2, Finset.card_union_of_disjoint hadj.2, V.2.1, W.2.1, Finset.card_univ, Fintype.card_fin] at e
    omega
  have hDset : Finset.univ.filter (fun x : Fin (2 * k + 4) => x ∉ V.1 ∪ W.1) =
      {a, cycSucc a, b, cycSucc b} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    exact hD x
  rw [hDset] at hcardD
  have hba : b ≠ a := by
    intro e
    rw [e] at hcardD
    have := Finset.card_le_card (show ({a, cycSucc a, a, cycSucc a} : Finset (Fin (2 * k + 4))) ⊆
      {a, cycSucc a} by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
    have h5 := Finset.card_le_two (a := a) (b := cycSucc a)
    omega
  have hba1 : b ≠ cycSucc a := by
    intro e
    rw [e] at hcardD
    have := Finset.card_le_card (show ({a, cycSucc a, cycSucc a, cycSucc (cycSucc a)} :
        Finset (Fin (2 * k + 4))) ⊆ {a, cycSucc a, cycSucc (cycSucc a)} by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      tauto)
    have h5 := Finset.card_le_three (a := a) (b := cycSucc a) (c := cycSucc (cycSucc a))
    omega
  have hb1a : cycSucc b ≠ a := by
    intro e
    rw [e] at hcardD
    have := Finset.card_le_card (show ({a, cycSucc a, b, a} : Finset (Fin (2 * k + 4))) ⊆
      {a, cycSucc a, b} by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
    have h5 := Finset.card_le_three (a := a) (b := cycSucc a) (c := b)
    omega
  -- the rotation by `r = n - a`
  set r := 2 * k + 4 - a.val with hr
  have hrle : r ≤ 2 * k + 4 := by omega
  have hra : rot r a = ⟨0, by omega⟩ := by
    apply Fin.ext
    show (a.val + r) % (2 * k + 4) = 0
    rw [show a.val + r = 2 * k + 4 by omega, Nat.mod_self]
  have hra1 : rot r (cycSucc a) = ⟨1, by omega⟩ := by
    rw [rot_cycSucc, hra]
    apply Fin.ext
    show (0 + 1) % (2 * k + 4) = 1
    rw [Nat.mod_eq_of_lt (by omega)]
  have hinv : ∀ x y : Fin (2 * k + 4), rot (2 * k + 4 - r) x = y ↔ x = rot r y := by
    intro x y
    constructor
    · rintro rfl
      exact (rot_of_add (by omega) x).symm
    · rintro rfl
      exact rot_of_add (by omega) y
  set b' := (rot r b).val with hb'
  have hb'0 : b' ≠ 0 := by
    intro e
    apply hba
    apply rot_injective r
    rw [hra]
    exact Fin.ext e
  have hb'1 : b' ≠ 1 := by
    intro e
    apply hba1
    apply rot_injective r
    rw [hra1]
    exact Fin.ext e
  have hb'lt : b' < 2 * k + 4 := (rot r b).isLt
  have hb'n : b' + 1 ≠ 2 * k + 4 := by
    intro e
    apply hb1a
    apply rot_injective r
    rw [hra, rot_cycSucc]
    apply Fin.ext
    show (b' + 1) % (2 * k + 4) = 0
    rw [e, Nat.mod_self]
  have hrb1 : (rot r (cycSucc b)).val = b' + 1 := by
    rw [rot_cycSucc]
    show (b' + 1) % (2 * k + 4) = b' + 1
    rw [Nat.mod_eq_of_lt (by omega)]
  -- the cyclic distances in the rotated position
  have hf1 : fwd (cycSucc a) b = b' - 1 := by
    rw [← fwd_rot r, hra1, fwd_eq]
    show (if 1 ≤ b' then b' - 1 else b' + (2 * k + 4) - 1) = b' - 1
    rw [ite_eq_left (show 1 ≤ b' by omega)]
  have hf2 : fwd (cycSucc b) a = 2 * k + 4 - b' - 1 := by
    rw [← fwd_rot r, hra, fwd_eq, hrb1]
    show (if b' + 1 ≤ 0 then 0 - (b' + 1) else 0 + (2 * k + 4) - (b' + 1)) = 2 * k + 4 - b' - 1
    rw [ite_eq_right (show ¬ (b' + 1 ≤ 0) by omega)]
    omega
  rw [hf1] at h1 h2
  rw [hf2] at h3 h4
  -- apply the rotated form
  apply colorable_of_rot r
  apply lemma62 k (rotV r V) (rotV r W) b' (rotV_adj r hadj) (hint.rotSet r)
  · intro x
    have e1 : x ∉ (rotV r V).1 ∪ (rotV r W).1 ↔ rot (2 * k + 4 - r) x ∉ V.1 ∪ W.1 := by
      show x ∉ rotSet r V.1 ∪ rotSet r W.1 ↔ _
      rw [Finset.mem_union, Finset.mem_union, mem_rotSet_iff hrle, mem_rotSet_iff hrle]
    rw [e1, hD, hinv, hinv, hinv, hinv, hra, hra1]
    simp only [Fin.ext_iff, hrb1, ← hb']
  · omega
  · omega
  · omega
  · omega

/-- Lemma 6.2 in general position, relative to the named input `premise_LS (2k+4) k`: the edge `VW` is critical. -/
theorem lemma62_general_critical : stmt_lemma62_general_critical := by
  intro k V W a b hLS hadj hint hD h1 h2 h3 h4
  have hcol := lemma62_general k V W a b hadj hint hD h1 h2 h3 h4
  unfold IsCriticalEdge
  have e : 2 * k + 4 - 2 * k + 1 = 5 := by omega
  have h5 : ((SG (2 * k + 4) k).deleteEdges {s(V, W)}).chromaticNumber ≤ ((5 : ℕ) : ℕ∞) := hcol.chromaticNumber_le
  have h6 : ¬ (SG (2 * k + 4) k).chromaticNumber ≤ ((5 : ℕ) : ℕ∞) := fun h => by
    apply hLS
    rw [e]
    exact SimpleGraph.chromaticNumber_le_iff_colorable.mp h
  exact lt_of_le_of_lt h5 (not_le.mp h6)

end SGCrit
