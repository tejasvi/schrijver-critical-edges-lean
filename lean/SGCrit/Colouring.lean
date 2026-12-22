import SGCrit.Special

/-!
# The colouring `f` of Section 3, and the colouring part of the proof of Theorem 1.1 (from Lemma 3.1)

The colours are `none` (the special colour `s`) and `some c` with `c ∈ D`. The colouring `f` (`colour`) is
defined as follows.
* `f(Z_e) = c_e` for every special edge `e ≠ {V, W}`.
* `f(U) = s` for every other special vertex `U`.
* If `U ∩ D ≠ ∅`: an element `c ∈ U ∩ D` is blocked for `U` if `c = c_e` and `Z_e ∩ U = ∅` for some special edge
  `e ≠ {V, W}`, and `f(U)` is the largest element of `U ∩ D` that is not blocked for `U`. Lemma 3.1
  (`Edge.key`, via `Edge.isZe_blocks`) shows that such an element exists.

`colour_proper`: `f` gives different colours to the two ends of every edge of `SG(n,k)` other than `VW`.
-/

namespace SGCrit

namespace Edge

variable {n k : ℕ} (E : Edge n k)

/-- `c` is blocked for `U`: `c = c_e` and `Z_e ∩ U = ∅` for some special edge `e ≠ {V, W}`. -/
def Blocked (U : Finset (Fin n)) (c : Fin n) : Prop := ∃ Z, E.IsZe Z c ∧ Disjoint Z U

open Classical in
/-- The colouring `f` of Section 3 (`none` is the special colour `s`). -/
noncomputable def colour (U : Finset (Fin n)) : Option (Fin n) :=
  if h : ∃ c, E.IsZe U c then some h.choose
  else if U ⊆ E.V ∪ E.W then none
  else if h' : (U.filter (fun c => E.InD c ∧ ¬ E.Blocked U c)).Nonempty then
    some ((U.filter (fun c => E.InD c ∧ ¬ E.Blocked U c)).max' h')
  else none

theorem colour_of_isZe {U : Finset (Fin n)} {c : Fin n} (h : E.IsZe U c) : E.colour U = some c := by
  have hex : ∃ c, E.IsZe U c := ⟨c, h⟩
  unfold colour
  rw [dite_eq_left hex]
  exact congrArg some (E.isZe_c_unique h hex.choose_spec)

theorem colour_of_special {U : Finset (Fin n)} (hsub : U ⊆ E.V ∪ E.W) (h : ¬ ∃ c, E.IsZe U c) :
    E.colour U = none := by
  unfold colour
  rw [dite_eq_right h, ite_eq_left hsub]

/-- If `U` meets `D`, then `f(U)` is an element of `U ∩ D` that is not blocked for `U` (Lemma 3.1). -/
theorem colour_of_nonspecial {U : Finset (Fin n)} (hU : CycIndep U) (hUk : U.card = k)
    (hsub : ¬ U ⊆ E.V ∪ E.W) :
    ∃ c ∈ U, E.InD c ∧ ¬ E.Blocked U c ∧ E.colour U = some c := by
  classical
  obtain ⟨x, hxU, hxD⟩ : ∃ x ∈ U, E.InD x := by
    obtain ⟨x, hxU, hx⟩ := Finset.not_subset.mp hsub
    exact ⟨x, hxU, fun h => hx (Finset.mem_union_left _ h), fun h => hx (Finset.mem_union_right _ h)⟩
  obtain ⟨c, hcU, hcD, hcB⟩ := E.key hU hUk hxU hxD
  have hcfree : ¬ E.Blocked U c := fun ⟨Z, hZ, hZU⟩ => hcB ⟨Z, E.isZe_blocks hZ hZU⟩
  have hnoZe : ¬ ∃ c', E.IsZe U c' := fun ⟨c', h'⟩ => hsub (E.isZe_spec h').2.1
  unfold colour
  rw [dite_eq_right hnoZe, ite_eq_right hsub]
  split_ifs with h3
  · have hmem := Finset.max'_mem _ h3
    rw [Finset.mem_filter] at hmem
    exact ⟨_, hmem.1, hmem.2.1, hmem.2.2, rfl⟩
  · exact (h3 ⟨c, Finset.mem_filter.mpr ⟨hcU, hcD, hcfree⟩⟩).elim

/-- `f` uses only the colour `s` and the colours `c ∈ D`. -/
theorem colour_mem_D {U : Finset (Fin n)} {c : Fin n} (h : E.colour U = some c) : E.InD c := by
  classical
  unfold colour at h
  by_cases h1 : ∃ c, E.IsZe U c
  · rw [dite_eq_left h1] at h
    rw [← Option.some_injective _ h]
    exact (E.isZe_spec h1.choose_spec).1
  · rw [dite_eq_right h1] at h
    by_cases h2 : U ⊆ E.V ∪ E.W
    · rw [ite_eq_left h2] at h
      exact absurd h.symm (Option.some_ne_none c)
    · rw [ite_eq_right h2] at h
      by_cases h3 : (U.filter (fun c => E.InD c ∧ ¬ E.Blocked U c)).Nonempty
      · rw [dite_eq_left h3] at h
        have hmem := Finset.max'_mem _ h3
        rw [Finset.mem_filter] at hmem
        rw [← Option.some_injective _ h]
        exact hmem.2.1
      · rw [dite_eq_right h3] at h
        exact absurd h.symm (Option.some_ne_none c)

/-- Colouring part of the proof of Theorem 1.1 (from Lemma 3.1): `f` is proper on `SG(n,k) - VW`. -/
theorem colour_proper {U U' : Finset (Fin n)} (hU : CycIndep U) (hU' : CycIndep U') (hUk : U.card = k)
    (hU'k : U'.card = k) (hdisj : Disjoint U U') (hne1 : ¬ (U = E.V ∧ U' = E.W))
    (hne2 : ¬ (U = E.W ∧ U' = E.V)) : E.colour U ≠ E.colour U' := by
  by_cases hsU : U ⊆ E.V ∪ E.W <;> by_cases hsU' : U' ⊆ E.V ∪ E.W
  · -- a special edge other than `{V, W}`: one end is `Z_e`, the other has colour `s`
    have hs : E.IsSpecialEdge U U' := ⟨hsU, hsU', hdisj, hUk, hU'k, hU, hU'⟩
    rcases E.exists_isZe hs hne1 hne2 with ⟨c, hc⟩ | ⟨c, hc⟩
    · rw [E.colour_of_isZe hc]
      have hnot : ¬ ∃ c', E.IsZe U' c' := by
        rintro ⟨c', hc'⟩
        rw [E.special_eq_sdiff hs] at hc'
        exact E.isZe_compl hc hc'
      rw [E.colour_of_special hsU' hnot]
      exact Option.some_ne_none c
    · rw [E.colour_of_isZe hc]
      have hnot : ¬ ∃ c', E.IsZe U c' := by
        rintro ⟨c', hc'⟩
        rw [E.special_eq_sdiff (E.special_symm hs)] at hc'
        exact E.isZe_compl hc hc'
      rw [E.colour_of_special hsU hnot]
      exact (Option.some_ne_none c).symm
  · -- `U` special, `U'` meets `D`
    obtain ⟨c, -, -, hcB, hcol⟩ := E.colour_of_nonspecial hU' hU'k hsU'
    rw [hcol]
    intro h
    by_cases hz : ∃ c', E.IsZe U c'
    · obtain ⟨c', hc'⟩ := hz
      rw [E.colour_of_isZe hc'] at h
      have hcc : c' = c := Option.some_injective _ h
      rw [hcc] at hc'
      exact hcB ⟨U, hc', hdisj⟩
    · rw [E.colour_of_special hsU hz] at h
      exact absurd h.symm (Option.some_ne_none c)
  · -- `U` meets `D`, `U'` special
    obtain ⟨c, -, -, hcB, hcol⟩ := E.colour_of_nonspecial hU hUk hsU
    rw [hcol]
    intro h
    by_cases hz : ∃ c', E.IsZe U' c'
    · obtain ⟨c', hc'⟩ := hz
      rw [E.colour_of_isZe hc'] at h
      have hcc : c' = c := (Option.some_injective _ h).symm
      rw [hcc] at hc'
      exact hcB ⟨U', hc', hdisj.symm⟩
    · rw [E.colour_of_special hsU' hz] at h
      exact absurd h (Option.some_ne_none c)
  · -- both meet `D`: their colours lie in `U` and in `U'`, which are disjoint
    obtain ⟨c, hcU, -, -, hcol⟩ := E.colour_of_nonspecial hU hUk hsU
    obtain ⟨c', hcU', -, -, hcol'⟩ := E.colour_of_nonspecial hU' hU'k hsU'
    rw [hcol, hcol']
    intro h
    have hcc : c = c' := Option.some_injective _ h
    rw [← hcc] at hcU'
    exact Finset.disjoint_left.mp hdisj hcU hcU'

/-- Theorem 1.1, colouring part, for a normalised edge: a map from subsets of `Fin n` to the colours `s` and
`D` that is proper on `SG(n,k) - VW`. -/
theorem exists_colouring :
    ∃ col : Finset (Fin n) → Option (Fin n),
      (∀ U c, col U = some c → E.InD c) ∧
      ∀ U U', CycIndep U → CycIndep U' → U.card = k → U'.card = k → Disjoint U U' →
        ¬ (U = E.V ∧ U' = E.W) → ¬ (U = E.W ∧ U' = E.V) → col U ≠ col U' :=
  ⟨E.colour, fun _ _ h => E.colour_mem_D h,
    fun _ _ hU hU' hUk hU'k hd h1 h2 => E.colour_proper hU hU' hUk hU'k hd h1 h2⟩

end Edge

end SGCrit
