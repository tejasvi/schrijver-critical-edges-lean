import SGCrit.Main
import SGCrit.Spec2

/-!
# Lemma 5.1 and the basic colouring (Section 5 of the note)

In this file `VW` is any edge of `SG(n,k)`; no end needs to be regular. The colours are `none` (the special colour
`s`) and `some c` with `c ∉ V ∪ W`, i.e. `c ∈ D`.

* `colorable_of_assign`: a map from the vertices to these colours that is proper on `SG(n,k) - VW` gives a proper
  colouring of `SG(n,k) - VW` with `n - 2k + 1` colours.
* `basic_colouring`: if `{V, W}` is the only special edge, then the basic colouring (every vertex `U` that meets
  `D` receives an element of `U ∩ D`, every other vertex receives `s`) is proper on `SG(n,k) - VW`.
* `lemma51 : stmt_lemma51` (Lemma 5.1, colouring part) and `lemma51_critical : stmt_lemma51_critical`.
-/

namespace SGCrit

variable {n k : ℕ}

/-- A special edge covers `V ∪ W`. -/
theorem IsSpecialPair.union {V W X Y : Finset (Fin n)} (hV : V.card = k) (hW : W.card = k)
    (hd : Disjoint V W) (h : IsSpecialPair k V W X Y) : X ∪ Y = V ∪ W := by
  obtain ⟨hX, hY, hXY, hXc, hYc, -, -⟩ := h
  apply Finset.eq_of_subset_of_card_le (Finset.union_subset hX hY)
  rw [Finset.card_union_of_disjoint hd, Finset.card_union_of_disjoint hXY, hV, hW, hXc, hYc]

/-- In a special edge `{X, Y}`, the end `Y` consists of the elements of `V ∪ W` outside `X`. -/
theorem IsSpecialPair.mem_right {V W X Y : Finset (Fin n)} (hV : V.card = k) (hW : W.card = k)
    (hd : Disjoint V W) (h : IsSpecialPair k V W X Y) {x : Fin n} : x ∈ Y ↔ x ∈ V ∪ W ∧ x ∉ X := by
  rw [← h.union hV hW hd, Finset.mem_union]
  constructor
  · intro hy
    exact ⟨Or.inr hy, fun hx => Finset.disjoint_left.mp h.2.2.1 hx hy⟩
  · rintro ⟨hx | hy, hnx⟩
    · exact absurd hx hnx
    · exact hy

/-- A colouring by `s` and the elements outside `V ∪ W` that is proper on `SG(n,k) - VW` gives a proper colouring
of `SG(n,k) - VW` with `n - 2k + 1` colours. -/
theorem colorable_of_assign (V W : SGVert n k) (hdisj : Disjoint V.1 W.1) (f : SGVert n k → Option (Fin n))
    (hf : ∀ U c, f U = some c → c ∉ V.1 ∪ W.1)
    (hprop : ∀ U U', (SG n k).Adj U U' → s(U, U') ≠ s(V, W) → f U ≠ f U') :
    ((SG n k).deleteEdges {s(V, W)}).Colorable (n - 2 * k + 1) := by
  let D : Finset (Fin n) := Finset.univ \ (V.1 ∪ W.1)
  have hD : ∀ U : SGVert n k, ∀ c ∈ f U, c ∈ D := by
    intro U c hc
    simp only [D, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact hf U c hc
  have hDcard : D.card = n - 2 * k := by
    simp only [D]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_union_of_disjoint hdisj, V.2.1, W.2.1,
      Finset.card_univ, Fintype.card_fin]
    omega
  have hcard : Fintype.card (Option D) = n - 2 * k + 1 := by
    rw [Fintype.card_option, Fintype.card_coe, hDcard]
  rw [← hcard]
  refine (SimpleGraph.Coloring.mk
    (fun U => (f U).pmap (fun c hc => (⟨c, hc⟩ : D)) (hD U)) ?_).colorable
  intro U U' hUU'
  rw [SimpleGraph.deleteEdges_adj] at hUU'
  obtain ⟨hadj, hnot⟩ := hUU'
  have hnot' : s(U, U') ≠ s(V, W) := fun h => hnot (Set.mem_singleton_iff.mpr h)
  intro h
  exact hprop U U' hadj hnot' (pmap_subtype_inj _ _ h)

/-- If the ends of an edge `UU'` are the ends of `VW` as sets, then `s(U, U') = s(V, W)`. -/
theorem sym2_eq_of_special {V W U U' : SGVert n k}
    (h : (U.1 = V.1 ∧ U'.1 = W.1) ∨ (U.1 = W.1 ∧ U'.1 = V.1)) : s(U, U') = s(V, W) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [Subtype.ext h1, Subtype.ext h2]
  · rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]

theorem cycPred_ne_cycSucc {c : Fin n} (hn : 3 ≤ n) : cycPred c ≠ cycSucc c := by
  intro h
  have hc := c.isLt
  have h' := congrArg Fin.val h
  rcases Nat.eq_zero_or_pos c.val with h0 | h0
  · rw [cycPred_val_of_zero h0, cycSucc_val_of_lt (by omega)] at h'
    omega
  · by_cases h1 : c.val + 1 < n
    · rw [cycPred_val_of_pos h0, cycSucc_val_of_lt h1] at h'
      omega
    · rw [cycPred_val_of_pos h0, cycSucc_val_of_eq (by omega)] at h'
      omega

/-! ### The basic colouring -/

open Classical in
/-- The basic colouring: a vertex that meets `D` receives an element of `U ∩ D`, every other vertex receives `s`. -/
noncomputable def colBasic (V W U : SGVert n k) : Option (Fin n) :=
  if h : ∃ x, x ∈ U.1 ∧ x ∉ V.1 ∪ W.1 then some h.choose else none

theorem colBasic_S {V W U : SGVert n k} (h : U.1 ⊆ V.1 ∪ W.1) : colBasic V W U = none := by
  have h' : ¬ ∃ x, x ∈ U.1 ∧ x ∉ V.1 ∪ W.1 := fun ⟨x, hx, hx'⟩ => hx' (h hx)
  unfold colBasic
  rw [dite_eq_right h']

theorem colBasic_N {V W U : SGVert n k} (h : ¬ U.1 ⊆ V.1 ∪ W.1) :
    ∃ x, x ∈ U.1 ∧ x ∉ V.1 ∪ W.1 ∧ colBasic V W U = some x := by
  have h' : ∃ x, x ∈ U.1 ∧ x ∉ V.1 ∪ W.1 := by
    obtain ⟨x, hx, hx'⟩ := Finset.not_subset.mp h
    exact ⟨x, hx, hx'⟩
  refine ⟨h'.choose, h'.choose_spec.1, h'.choose_spec.2, ?_⟩
  unfold colBasic
  rw [dite_eq_left h']

/-- The basic colouring: if `{V, W}` is the only special edge, then `SG(n,k) - VW` has a proper colouring with
`n - 2k + 1` colours. -/
theorem basic_colouring (V W : SGVert n k) (hadj : (SG n k).Adj V W)
    (honly : ∀ X Y : Finset (Fin n), IsSpecialPair k V.1 W.1 X Y →
      (X = V.1 ∧ Y = W.1) ∨ (X = W.1 ∧ Y = V.1)) :
    ((SG n k).deleteEdges {s(V, W)}).Colorable (n - 2 * k + 1) := by
  obtain ⟨-, hdisj⟩ := hadj
  refine colorable_of_assign V W hdisj (colBasic V W) ?_ ?_
  · intro U c hc
    by_cases h : U.1 ⊆ V.1 ∪ W.1
    · rw [colBasic_S h] at hc
      exact absurd hc (Option.some_ne_none c).symm
    · obtain ⟨x, -, hx, hfx⟩ := colBasic_N h
      rw [hfx] at hc
      rw [← Option.some_injective _ hc]
      exact hx
  · intro U U' hUU' hne
    obtain ⟨-, hd⟩ := hUU'
    by_cases hU : U.1 ⊆ V.1 ∪ W.1 <;> by_cases hU' : U'.1 ⊆ V.1 ∪ W.1
    · exact absurd (sym2_eq_of_special (honly U.1 U'.1 ⟨hU, hU', hd, U.2.1, U'.2.1, U.2.2, U'.2.2⟩)) hne
    · obtain ⟨x, -, -, hx⟩ := colBasic_N hU'
      rw [colBasic_S hU, hx]
      exact (Option.some_ne_none x).symm
    · obtain ⟨x, -, -, hx⟩ := colBasic_N hU
      rw [colBasic_S hU', hx]
      exact Option.some_ne_none x
    · obtain ⟨x, hxU, -, hx⟩ := colBasic_N hU
      obtain ⟨x', hxU', -, hx'⟩ := colBasic_N hU'
      rw [hx, hx']
      intro h
      rw [Option.some_injective _ h] at hxU
      exact Finset.disjoint_left.mp hd hxU hxU'

/-! ### Lemma 5.1 -/

open Classical in
/-- The colouring of the proof of Lemma 5.1: `f(X) = c`, `f(U) = s` for every other special vertex `U`, and a
vertex `U` that meets `D` receives an element of `U ∩ D`, chosen different from `c` if `U ∩ X = ∅`. -/
noncomputable def col51 (V W : SGVert n k) (X : Finset (Fin n)) (c : Fin n) (U : SGVert n k) : Option (Fin n) :=
  if U.1 = X then some c
  else if U.1 ⊆ V.1 ∪ W.1 then none
  else if h : ∃ x, x ∈ U.1 ∧ x ∉ V.1 ∪ W.1 ∧ (Disjoint U.1 X → x ≠ c) then some h.choose
  else none

theorem col51_X {V W U : SGVert n k} {X : Finset (Fin n)} {c : Fin n} (h : U.1 = X) :
    col51 V W X c U = some c := by
  unfold col51
  rw [ite_eq_left h]

theorem col51_S {V W U : SGVert n k} {X : Finset (Fin n)} {c : Fin n} (h1 : U.1 ≠ X)
    (h2 : U.1 ⊆ V.1 ∪ W.1) : col51 V W X c U = none := by
  unfold col51
  rw [ite_eq_right h1, ite_eq_left h2]

theorem col51_N {V W U : SGVert n k} {X : Finset (Fin n)} {c : Fin n} (hX : X ⊆ V.1 ∪ W.1)
    (h : ¬ U.1 ⊆ V.1 ∪ W.1) (hex : ∃ x, x ∈ U.1 ∧ x ∉ V.1 ∪ W.1 ∧ (Disjoint U.1 X → x ≠ c)) :
    ∃ x, x ∈ U.1 ∧ x ∉ V.1 ∪ W.1 ∧ (Disjoint U.1 X → x ≠ c) ∧ col51 V W X c U = some x := by
  have h1 : U.1 ≠ X := fun e => h (e ▸ hX)
  refine ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2.1, hex.choose_spec.2.2, ?_⟩
  unfold col51
  rw [ite_eq_right h1, ite_eq_right h, dite_eq_left hex]

/-- Lemma 5.1, colouring part (with no named input). -/
theorem lemma51 : stmt_lemma51 := by
  intro n k V W X Y c hadj hXY honly hcV hcW hpred hsucc
  obtain ⟨-, hdisj⟩ := hadj
  have hXs : X ⊆ V.1 ∪ W.1 := hXY.1
  have hcVW : c ∉ V.1 ∪ W.1 := by
    rw [Finset.mem_union]
    rintro (h | h)
    · exact hcV h
    · exact hcW h
  -- the choice for vertices that meet `D` is possible
  have hch : ∀ U : SGVert n k, ¬ U.1 ⊆ V.1 ∪ W.1 →
      ∃ x, x ∈ U.1 ∧ x ∉ V.1 ∪ W.1 ∧ (Disjoint U.1 X → x ≠ c) := by
    intro U hU
    obtain ⟨x, hxU, hx⟩ := Finset.not_subset.mp hU
    by_cases hd : Disjoint U.1 X
    · by_cases hxc : x = c
      · rw [hxc] at hxU
        by_contra hno'
        have hno : ∀ y : Fin n, y ∈ U.1 → y ∉ V.1 ∪ W.1 → y = c := fun y hy hy' => by
          by_contra hyc
          exact hno' ⟨y, hy, hy', fun _ => hyc⟩
        have hk : 1 ≤ k := by
          rw [← U.2.1]
          exact Finset.card_pos.mpr ⟨c, hxU⟩
        have hn3 : 3 ≤ n := by
          have h1 : (insert c (V.1 ∪ W.1)).card = 2 * k + 1 := by
            rw [Finset.card_insert_of_notMem hcVW, Finset.card_union_of_disjoint hdisj, V.2.1, W.2.1]
            omega
          have h2 := Finset.card_le_univ (insert c (V.1 ∪ W.1))
          rw [h1, Fintype.card_fin] at h2
          omega
        have hp : cycPred c ∈ Y := hpred _ (cycSucc_cycPred c)
        have hpU : cycPred c ∉ U.1 := fun h => U.2.2 _ h (by rw [cycSucc_cycPred]; exact hxU)
        have hqU : cycSucc c ∉ U.1 := U.2.2 c hxU
        have hpq : cycSucc c ≠ cycPred c := fun h => cycPred_ne_cycSucc hn3 h.symm
        have hq' : cycSucc c ∈ Y.erase (cycPred c) := Finset.mem_erase.mpr ⟨hpq, hsucc⟩
        have hsub : U.1.erase c ⊆ (Y.erase (cycPred c)).erase (cycSucc c) := by
          intro y hy
          obtain ⟨hyc, hyU⟩ := Finset.mem_erase.mp hy
          have hyVW : y ∈ V.1 ∪ W.1 := by
            by_contra h
            exact hyc (hno y hyU h)
          have hyX : y ∉ X := fun h => Finset.disjoint_left.mp hd hyU h
          have hyY : y ∈ Y := (hXY.mem_right V.2.1 W.2.1 hdisj).mpr ⟨hyVW, hyX⟩
          refine Finset.mem_erase.mpr ⟨fun e => hqU (e ▸ hyU), Finset.mem_erase.mpr ⟨fun e => hpU (e ▸ hyU), hyY⟩⟩
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hxU, Finset.card_erase_of_mem hq', Finset.card_erase_of_mem hp,
          U.2.1, hXY.2.2.2.2.1] at h1
        have h2 : 0 < (Y.erase (cycPred c)).card := Finset.card_pos.mpr ⟨_, hq'⟩
        rw [Finset.card_erase_of_mem hp, hXY.2.2.2.2.1] at h2
        omega
      · exact ⟨x, hxU, hx, fun _ => hxc⟩
    · exact ⟨x, hxU, hx, fun h => absurd h hd⟩
  refine colorable_of_assign V W hdisj (col51 V W X c) ?_ ?_
  · intro U c' hc'
    by_cases h1 : U.1 = X
    · rw [col51_X h1] at hc'
      rw [← Option.some_injective _ hc']
      exact hcVW
    · by_cases h2 : U.1 ⊆ V.1 ∪ W.1
      · rw [col51_S h1 h2] at hc'
        exact absurd hc' (Option.some_ne_none c').symm
      · obtain ⟨x, -, hx, -, hfx⟩ := col51_N hXs h2 (hch U h2)
        rw [hfx] at hc'
        rw [← Option.some_injective _ hc']
        exact hx
  · intro U U' hUU' hne
    obtain ⟨hUne, hd⟩ := hUU'
    by_cases hU : U.1 ⊆ V.1 ∪ W.1 <;> by_cases hU' : U'.1 ⊆ V.1 ∪ W.1
    · by_cases hX : U.1 = X
      · have hX' : U'.1 ≠ X := fun e => hUne (Subtype.ext (hX.trans e.symm))
        rw [col51_X hX, col51_S hX' hU']
        exact Option.some_ne_none c
      · by_cases hX' : U'.1 = X
        · rw [col51_S hX hU, col51_X hX']
          exact (Option.some_ne_none c).symm
        · exfalso
          rcases honly U.1 U'.1 ⟨hU, hU', hd, U.2.1, U'.2.1, U.2.2, U'.2.2⟩ with h | h | ⟨h1, -⟩ | ⟨-, h2⟩
          · exact hne (sym2_eq_of_special (Or.inl h))
          · exact hne (sym2_eq_of_special (Or.inr h))
          · exact hX h1
          · exact hX' h2
    · obtain ⟨x, -, -, hxc, hx⟩ := col51_N hXs hU' (hch U' hU')
      rw [hx]
      by_cases hX : U.1 = X
      · rw [col51_X hX]
        intro h
        have hdX : Disjoint U'.1 X := by
          rw [← hX]
          exact hd.symm
        exact hxc hdX (Option.some_injective _ h).symm
      · rw [col51_S hX hU]
        exact (Option.some_ne_none x).symm
    · obtain ⟨x, -, -, hxc, hx⟩ := col51_N hXs hU (hch U hU)
      rw [hx]
      by_cases hX : U'.1 = X
      · rw [col51_X hX]
        intro h
        have hdX : Disjoint U.1 X := by
          rw [← hX]
          exact hd
        exact hxc hdX (Option.some_injective _ h)
      · rw [col51_S hX hU']
        exact Option.some_ne_none x
    · obtain ⟨x, hxU, -, -, hx⟩ := col51_N hXs hU (hch U hU)
      obtain ⟨x', hxU', -, -, hx'⟩ := col51_N hXs hU' (hch U' hU')
      rw [hx, hx']
      intro h
      rw [Option.some_injective _ h] at hxU
      exact Finset.disjoint_left.mp hd hxU hxU'

/-- A proper colouring of `SG(n,k) - VW` with `n - 2k + 1` colours makes `VW` critical under the named input
`premise_LS n k`. -/
theorem critical_of_colorable {V W : SGVert n k} (hLS : premise_LS n k)
    (hcol : ((SG n k).deleteEdges {s(V, W)}).Colorable (n - 2 * k + 1)) : IsCriticalEdge (SG n k) s(V, W) := by
  unfold IsCriticalEdge
  have h1 : ((SG n k).deleteEdges {s(V, W)}).chromaticNumber ≤ ((n - 2 * k + 1 : ℕ) : ℕ∞) :=
    hcol.chromaticNumber_le
  have h2 : ¬ (SG n k).chromaticNumber ≤ ((n - 2 * k + 1 : ℕ) : ℕ∞) := fun h =>
    hLS (SimpleGraph.chromaticNumber_le_iff_colorable.mp h)
  exact lt_of_le_of_lt h1 (not_le.mp h2)

/-- Lemma 5.1 relative to the named input `premise_LS n k`. -/
theorem lemma51_critical : stmt_lemma51_critical := by
  intro n k V W X Y c hLS hadj hXY honly hcV hcW hpred hsucc
  exact critical_of_colorable hLS (lemma51 n k V W X Y c hadj hXY honly hcV hcW hpred hsucc)

end SGCrit
