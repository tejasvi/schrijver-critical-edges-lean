import SGCrit.Spec5
import SGCrit.Lemma61

/-!
# Lemma 6.1 as stated in the note (any number of colours)

`lemma61_gen : stmt_lemma61_gen` and `lemma61_gen_critical : stmt_lemma61_gen_critical`. The colouring is `col61`
of `SGCrit/Lemma61.lean`; only the existence of a colour that is not blocked changes. If every element of `T = U ∩ D`
is blocked, choose for each `c ∈ T` an index `sel c` with `c_{sel c} = c` and `U` disjoint from `Z_{sel c}`. If
`|T| = 1`, the argument of Lemma 5.1 applies; if `|T| ≥ 2`, the `k - |T|` elements of `U ∖ T` lie in
`(⋂_{c ∈ T} Y_{sel c}) ∖ N(T)`, which has fewer than `k - |T|` elements.
-/

namespace SGCrit

/-- Lemma 6.1 as stated in the note, colouring part (with no named input). -/
theorem lemma61_gen : stmt_lemma61_gen := by
  intro n k V W ι Z Y col ⟨hadj, hsp, hdist, honly, hcD, hnb, hT⟩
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
    · -- `T = U ∩ D` has at least two elements: the counting hypothesis
      let T := U.1.filter (fun y => y ∉ V.1 ∪ W.1)
      obtain ⟨x1, hx1U, hx1, hne⟩ : ∃ x1, x1 ∈ U.1 ∧ x1 ∉ V.1 ∪ W.1 ∧ x1 ≠ x0 := by
        by_contra hno'
        exact hone (fun y hy hy' => by
          by_contra hyx
          exact hno' ⟨y, hy, hy', hyx⟩)
      have hT2 : 2 ≤ T.card := by
        have hsub2 : ({x0, x1} : Finset (Fin n)) ⊆ T := by
          intro y hy
          rcases Finset.mem_insert.mp hy with e | e
          · rw [e]
            exact Finset.mem_filter.mpr ⟨hx0U, hx0⟩
          · rw [Finset.mem_singleton.mp e]
            exact Finset.mem_filter.mpr ⟨hx1U, hx1⟩
        have h2 : ({x0, x1} : Finset (Fin n)).card = 2 := Finset.card_pair_eq_two_iff.mpr (Ne.symm hne)
        have h3 := Finset.card_le_card hsub2
        omega
      have hblT : ∀ c ∈ T, ∃ i, col i = c ∧ Disjoint U.1 (Z i) := fun c hc =>
        hbl c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2
      let sel : Fin n → ι := fun c => if h : c ∈ T then (hblT c h).choose else i0
      have hsel : ∀ c ∈ T, col (sel c) = c ∧ Disjoint U.1 (Z (sel c)) := by
        intro c hc
        have e : sel c = (hblT c hc).choose := by
          show (if h : c ∈ T then (hblT c h).choose else i0) = (hblT c hc).choose
          rw [dite_eq_left hc]
        rw [e]
        exact (hblT c hc).choose_spec
      have hsub : U.1 \ T ⊆ Finset.univ.filter (fun x : Fin n => (∀ c ∈ T, x ∈ Y (sel c)) ∧
          ∀ c ∈ T, cycSucc x ≠ c ∧ x ≠ cycSucc c) := by
        intro y hy
        obtain ⟨hyU, hyT⟩ := Finset.mem_sdiff.mp hy
        have hyVW : y ∈ V.1 ∪ W.1 := by
          by_contra h
          exact hyT (Finset.mem_filter.mpr ⟨hyU, h⟩)
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun c hc => ?_, fun c hc => ?_⟩
        · exact hmemY (sel c) y hyVW (fun h => Finset.disjoint_left.mp (hsel c hc).2 hyU h)
        · exact hnU y c hyU (Finset.mem_filter.mp hc).1
      have h1 := Finset.card_le_card hsub
      have h2 := hT T sel hT2 (fun c hc => (hsel c hc).1)
      have h3 : (U.1 \ T).card = k - T.card := by
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), U.2.1]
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


/-- Lemma 6.1 as stated in the note, relative to the named input `premise_LS n k`: the edge `VW` is critical. -/
theorem lemma61_gen_critical : stmt_lemma61_gen_critical := by
  intro n k V W ι Z Y col hLS h
  have hcol := lemma61_gen n k V W ι Z Y col h
  unfold IsCriticalEdge
  have h1 : ((SG n k).deleteEdges {s(V, W)}).chromaticNumber ≤ ((n - 2 * k + 1 : ℕ) : ℕ∞) :=
    hcol.chromaticNumber_le
  have h2 : ¬ (SG n k).chromaticNumber ≤ ((n - 2 * k + 1 : ℕ) : ℕ∞) := fun h' =>
    hLS (SimpleGraph.chromaticNumber_le_iff_colorable.mp h')
  exact lt_of_le_of_lt h1 (not_le.mp h2)

end SGCrit
