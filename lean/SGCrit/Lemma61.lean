import SGCrit.Lemma51
import SGCrit.Spec3

/-!
# Lemma 6.1 in the case of at most two colours (Section 6 of the note)

The colouring of the proof of Lemma 6.1: `f(Z_i) = c_i`, every other special vertex receives the special colour
`s` (`none`), and a vertex `U` that meets `D` receives an element of `U ∩ D` that is not in
`B(U) = {c_i : U ∩ Z_i = ∅}`. Such an element exists: suppose that every element of `U ∩ D` lies in `B(U)`. If
`U ∩ D = {x}`, the argument of Lemma 5.1 gives a contradiction. Otherwise `U ∩ D = {c, c'}` with `c ≠ c'`, and the
counting hypothesis gives one.

`lemma61 : stmt_lemma61`.
-/

namespace SGCrit

variable {n k : ℕ}

open Classical in
/-- The colouring of the proof of Lemma 6.1 (`none` is the special colour `s`). -/
noncomputable def col61 (V W : SGVert n k) {ι : Type} (Z : ι → Finset (Fin n)) (col : ι → Fin n)
    (U : SGVert n k) : Option (Fin n) :=
  if h : ∃ i, U.1 = Z i then some (col h.choose)
  else if U.1 ⊆ V.1 ∪ W.1 then none
  else if h' : ∃ x, x ∈ U.1 ∧ x ∉ V.1 ∪ W.1 ∧ ∀ i, col i = x → ¬ Disjoint U.1 (Z i) then some h'.choose
  else none

theorem col61_Z {V W U : SGVert n k} {ι : Type} {Z : ι → Finset (Fin n)} {col : ι → Fin n}
    (hinj : ∀ i j, Z i = Z j → i = j) {i : ι} (h : U.1 = Z i) : col61 V W Z col U = some (col i) := by
  have hex : ∃ i, U.1 = Z i := ⟨i, h⟩
  unfold col61
  rw [dite_eq_left hex]
  rw [hinj _ _ (hex.choose_spec.symm.trans h)]

theorem col61_S {V W U : SGVert n k} {ι : Type} {Z : ι → Finset (Fin n)} {col : ι → Fin n}
    (h1 : ¬ ∃ i, U.1 = Z i) (h2 : U.1 ⊆ V.1 ∪ W.1) : col61 V W Z col U = none := by
  unfold col61
  rw [dite_eq_right h1, ite_eq_left h2]

theorem col61_N {V W U : SGVert n k} {ι : Type} {Z : ι → Finset (Fin n)} {col : ι → Fin n}
    (hZ : ∀ i, Z i ⊆ V.1 ∪ W.1) (h : ¬ U.1 ⊆ V.1 ∪ W.1)
    (hex : ∃ x, x ∈ U.1 ∧ x ∉ V.1 ∪ W.1 ∧ ∀ i, col i = x → ¬ Disjoint U.1 (Z i)) :
    ∃ x, x ∈ U.1 ∧ x ∉ V.1 ∪ W.1 ∧ (∀ i, col i = x → ¬ Disjoint U.1 (Z i)) ∧ col61 V W Z col U = some x := by
  have h1 : ¬ ∃ i, U.1 = Z i := fun ⟨i, hi⟩ => h (hi ▸ hZ i)
  refine ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2.1, hex.choose_spec.2.2, ?_⟩
  unfold col61
  rw [dite_eq_right h1, ite_eq_right h, dite_eq_left hex]

/-- Lemma 6.1 in the case of at most two colours (with no named input). -/
theorem lemma61 : stmt_lemma61 := by
  intro n k V W ι Z Y col c c' hadj hsp hdist honly hcol hcD hnb hT
  obtain ⟨-, hdisj⟩ := hadj
  have hZs : ∀ i, Z i ⊆ V.1 ∪ W.1 := fun i => (hsp i).1
  have hinj : ∀ i j, Z i = Z j → i = j := fun i j h => hdist i j (Or.inl h)
  have hmemY : ∀ i y, y ∈ V.1 ∪ W.1 → y ∉ Z i → y ∈ Y i := fun i y h1 h2 =>
    ((hsp i).mem_right V.2.1 W.2.1 hdisj).mpr ⟨h1, h2⟩
  have hcVW : ∀ i, col i ∉ V.1 ∪ W.1 := fun i h => by
    rcases Finset.mem_union.mp h with h' | h'
    · exact (hcD i).1 h'
    · exact (hcD i).2 h'
  -- every vertex meeting `D` has an element of `U ∩ D` that is not blocked
  have hch : ∀ U : SGVert n k, ¬ U.1 ⊆ V.1 ∪ W.1 →
      ∃ x, x ∈ U.1 ∧ x ∉ V.1 ∪ W.1 ∧ ∀ i, col i = x → ¬ Disjoint U.1 (Z i) := by
    intro U hU
    by_contra hno
    have hbl : ∀ x, x ∈ U.1 → x ∉ V.1 ∪ W.1 → ∃ i, col i = x ∧ Disjoint U.1 (Z i) := by
      intro x hx hx'
      by_contra h
      exact hno ⟨x, hx, hx', fun i hi hd => h ⟨i, hi, hd⟩⟩
    obtain ⟨x0, hx0U, hx0⟩ := Finset.not_subset.mp hU
    obtain ⟨i0, hi0, hd0⟩ := hbl x0 hx0U hx0
    have hk : 1 ≤ k := by
      rw [← U.2.1]
      exact Finset.card_pos.mpr ⟨x0, hx0U⟩
    have hn3 : 3 ≤ n := by
      have h1 : (insert x0 (V.1 ∪ W.1)).card = 2 * k + 1 := by
        rw [Finset.card_insert_of_notMem hx0, Finset.card_union_of_disjoint hdisj, V.2.1, W.2.1]
        omega
      have h2 := Finset.card_le_univ (insert x0 (V.1 ∪ W.1))
      rw [h1, Fintype.card_fin] at h2
      omega
    -- elements of `U` next to an element of `U`
    have hnU : ∀ y x, y ∈ U.1 → x ∈ U.1 → cycSucc y ≠ x ∧ y ≠ cycSucc x := fun y x hy hx =>
      ⟨fun e => U.2.2 y hy (e ▸ hx), fun e => U.2.2 x hx (e ▸ hy)⟩
    by_cases hone : ∀ y, y ∈ U.1 → y ∉ V.1 ∪ W.1 → y = x0
    · -- `U ∩ D = {x0}`: the argument of Lemma 5.1
      have hp : cycPred x0 ∈ Y i0 := (hnb i0).1 _ (by rw [cycSucc_cycPred, hi0])
      have hq : cycSucc x0 ∈ Y i0 := by
        have := (hnb i0).2
        rw [hi0] at this
        exact this
      have hpU : cycPred x0 ∉ U.1 := fun h => (hnU _ _ h hx0U).1 (cycSucc_cycPred x0)
      have hqU : cycSucc x0 ∉ U.1 := fun h => (hnU _ _ h hx0U).2 rfl
      have hpq : cycSucc x0 ≠ cycPred x0 := fun h => cycPred_ne_cycSucc hn3 h.symm
      have hq' : cycSucc x0 ∈ (Y i0).erase (cycPred x0) := Finset.mem_erase.mpr ⟨hpq, hq⟩
      have hsub : U.1.erase x0 ⊆ ((Y i0).erase (cycPred x0)).erase (cycSucc x0) := by
        intro y hy
        obtain ⟨hyx, hyU⟩ := Finset.mem_erase.mp hy
        have hyVW : y ∈ V.1 ∪ W.1 := by
          by_contra h
          exact hyx (hone y hyU h)
        have hyZ : y ∉ Z i0 := fun h => Finset.disjoint_left.mp hd0 hyU h
        refine Finset.mem_erase.mpr ⟨fun e => hqU (e ▸ hyU), Finset.mem_erase.mpr ⟨fun e => hpU (e ▸ hyU), ?_⟩⟩
        exact hmemY i0 y hyVW hyZ
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hx0U, Finset.card_erase_of_mem hq', Finset.card_erase_of_mem hp, U.2.1,
        (hsp i0).2.2.2.2.1] at h1
      have h2 : 0 < ((Y i0).erase (cycPred x0)).card := Finset.card_pos.mpr ⟨_, hq'⟩
      rw [Finset.card_erase_of_mem hp, (hsp i0).2.2.2.2.1] at h2
      omega
    · -- `U ∩ D = {c, c'}`: the counting hypothesis
      obtain ⟨x1, hx1U, hx1, hne⟩ : ∃ x1, x1 ∈ U.1 ∧ x1 ∉ V.1 ∪ W.1 ∧ x1 ≠ x0 := by
        by_contra hno'
        exact hone (fun y hy hy' => by
          by_contra hyx
          exact hno' ⟨y, hy, hy', hyx⟩)
      obtain ⟨i1, hi1, hd1⟩ := hbl x1 hx1U hx1
      have hcne : col i0 ≠ col i1 := by
        rw [hi0, hi1]
        exact fun h => hne h.symm
      have hTD : ∀ y, y ∈ U.1 → y ∉ V.1 ∪ W.1 → y = x0 ∨ y = x1 := by
        intro y hy hy'
        obtain ⟨i, hi, -⟩ := hbl y hy hy'
        rcases hcol i with h | h <;> rcases hcol i0 with h0 | h0 <;> rcases hcol i1 with h1 | h1
        · exact absurd (h0.trans h1.symm) hcne
        · exact Or.inl (hi.symm.trans (h.trans (h0.symm.trans hi0)))
        · exact Or.inr (hi.symm.trans (h.trans (h1.symm.trans hi1)))
        · exact absurd (h0.trans h1.symm) hcne
        · exact absurd (h0.trans h1.symm) hcne
        · exact Or.inr (hi.symm.trans (h.trans (h1.symm.trans hi1)))
        · exact Or.inl (hi.symm.trans (h.trans (h0.symm.trans hi0)))
        · exact absurd (h0.trans h1.symm) hcne
      have hx1' : x1 ∈ U.1.erase x0 := Finset.mem_erase.mpr ⟨hne, hx1U⟩
      have hsub : (U.1.erase x0).erase x1 ⊆ (Y i0 ∩ Y i1).filter (fun x => cycSucc x ≠ col i0 ∧
          x ≠ cycSucc (col i0) ∧ cycSucc x ≠ col i1 ∧ x ≠ cycSucc (col i1)) := by
        intro y hy
        obtain ⟨hy1, hy'⟩ := Finset.mem_erase.mp hy
        obtain ⟨hy0, hyU⟩ := Finset.mem_erase.mp hy'
        have hyVW : y ∈ V.1 ∪ W.1 := by
          by_contra h
          rcases hTD y hyU h with e | e
          · exact hy0 e
          · exact hy1 e
        have hyY0 : y ∈ Y i0 := hmemY i0 y hyVW (fun h => Finset.disjoint_left.mp hd0 hyU h)
        have hyY1 : y ∈ Y i1 := hmemY i1 y hyVW (fun h => Finset.disjoint_left.mp hd1 hyU h)
        simp only [Finset.mem_filter, Finset.mem_inter]
        rw [hi0, hi1]
        exact ⟨⟨hyY0, hyY1⟩, (hnU y x0 hyU hx0U).1, (hnU y x0 hyU hx0U).2, (hnU y x1 hyU hx1U).1,
          (hnU y x1 hyU hx1U).2⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hx1', Finset.card_erase_of_mem hx0U, U.2.1] at h1
      have h2 := hT i0 i1 hcne
      omega
  refine colorable_of_assign V W hdisj (col61 V W Z col) ?_ ?_
  · intro U x hx
    by_cases h1 : ∃ i, U.1 = Z i
    · obtain ⟨i, hi⟩ := h1
      rw [col61_Z hinj hi] at hx
      rw [← Option.some_injective _ hx]
      exact hcVW i
    · by_cases h2 : U.1 ⊆ V.1 ∪ W.1
      · rw [col61_S h1 h2] at hx
        exact absurd hx (Option.some_ne_none x).symm
      · obtain ⟨y, -, hy, -, hfy⟩ := col61_N hZs h2 (hch U h2)
        rw [hfy] at hx
        rw [← Option.some_injective _ hx]
        exact hy
  · intro U U' hUU' hne
    obtain ⟨hUne, hd⟩ := hUU'
    -- disjoint special vertices form `{V, W}` or some `e_i`
    have hsp2 : U.1 ⊆ V.1 ∪ W.1 → U'.1 ⊆ V.1 ∪ W.1 →
        (∃ i, (U.1 = Z i ∧ U'.1 = Y i) ∨ (U.1 = Y i ∧ U'.1 = Z i)) := by
      intro h1 h2
      rcases honly U.1 U'.1 ⟨h1, h2, hd, U.2.1, U'.2.1, U.2.2, U'.2.2⟩ with h | h | h
      · exact absurd (sym2_eq_of_special (Or.inl h)) hne
      · exact absurd (sym2_eq_of_special (Or.inr h)) hne
      · exact h
    by_cases hZ : ∃ i, U.1 = Z i <;> by_cases hZ' : ∃ j, U'.1 = Z j
    · -- two vertices `Z_i`, `Z_j` are never disjoint
      exfalso
      obtain ⟨i, hi⟩ := hZ
      obtain ⟨j, hj⟩ := hZ'
      obtain ⟨l, hl | hl⟩ := hsp2 (hi ▸ hZs i) (hj ▸ hZs j)
      · have e1 : i = l := hinj i l (hi.symm.trans hl.1)
        subst e1
        have e2 : j = i := hdist j i (Or.inr (hj.symm.trans hl.2))
        subst e2
        exact hUne (Subtype.ext (hi.trans hj.symm))
      · have e1 : j = l := hinj j l (hj.symm.trans hl.2)
        subst e1
        have e2 : i = j := hdist i j (Or.inr (hi.symm.trans hl.1))
        subst e2
        exact hUne (Subtype.ext (hi.trans hj.symm))
    · obtain ⟨i, hi⟩ := hZ
      rw [col61_Z hinj hi]
      by_cases h2 : U'.1 ⊆ V.1 ∪ W.1
      · rw [col61_S hZ' h2]
        exact Option.some_ne_none _
      · obtain ⟨y, -, -, hyb, hfy⟩ := col61_N hZs h2 (hch U' h2)
        rw [hfy]
        intro h
        have hyc : col i = y := Option.some_injective _ h
        exact hyb i hyc (by rw [← hi]; exact hd.symm)
    · obtain ⟨j, hj⟩ := hZ'
      rw [col61_Z hinj hj]
      by_cases h1 : U.1 ⊆ V.1 ∪ W.1
      · rw [col61_S hZ h1]
        exact (Option.some_ne_none _).symm
      · obtain ⟨y, -, -, hyb, hfy⟩ := col61_N hZs h1 (hch U h1)
        rw [hfy]
        intro h
        have hyc : col j = y := (Option.some_injective _ h).symm
        exact hyb j hyc (by rw [← hj]; exact hd)
    · by_cases h1 : U.1 ⊆ V.1 ∪ W.1 <;> by_cases h2 : U'.1 ⊆ V.1 ∪ W.1
      · exfalso
        obtain ⟨l, hl | hl⟩ := hsp2 h1 h2
        · exact hZ ⟨l, hl.1⟩
        · exact hZ' ⟨l, hl.2⟩
      · obtain ⟨y, -, -, -, hfy⟩ := col61_N hZs h2 (hch U' h2)
        rw [col61_S hZ h1, hfy]
        exact (Option.some_ne_none y).symm
      · obtain ⟨y, -, -, -, hfy⟩ := col61_N hZs h1 (hch U h1)
        rw [col61_S hZ' h2, hfy]
        exact Option.some_ne_none y
      · obtain ⟨y, hyU, -, -, hfy⟩ := col61_N hZs h1 (hch U h1)
        obtain ⟨y', hyU', -, -, hfy'⟩ := col61_N hZs h2 (hch U' h2)
        rw [hfy, hfy']
        intro h
        rw [Option.some_injective _ h] at hyU
        exact Finset.disjoint_left.mp hd hyU hyU'

end SGCrit
