import SGCrit.Shape.ChainStuck
import SGCrit.Main

/-!
# The colouring for Theorem 4.4

For an edge in the normal form `CEdge`: `colour` is the colouring `f` of the proof of Theorem 4.4, with `none` for the special colour `s`. A
special vertex `Z` with `Col Z c` gets the colour `c`. Any other vertex `U` gets an element of `U ∩ D` that is not blocked for `U`, if there
is one, and `none` otherwise. `colour_proper`: this is a proper colouring of `SG(n,k) - VW`, by the following facts.

* `exists_flip`, `some_end`, `not_both`: of the two ends of a special edge other than `{V, W}` exactly one has a colour in `D`.
* `col_of_stuck`, `stuck_common`: a special vertex disjoint from a stuck vertex has a colour in `D`, and two stuck vertices meet. -/

namespace SGCrit.Shape

variable {n k : ℕ}

namespace CEdge

variable {E : CEdge n k}

theorem X_eq {X X' Y : Finset (Fin n)} {q q' : Fin n} (h : E.Fl X Y q) (h' : E.Fl X' Y q') : X' = X := by
  ext x
  rw [flip_X_iff h', flip_X_iff h]

/-- The two ends of a special edge do not both have colours in `D`. -/
theorem not_both {X Y : Finset (Fin n)} {q c c' : Fin n} (h : E.Fl X Y q) (hX : E.Col X c) (hY : E.Col Y c') : False := by
  have ht2 := E.t2
  have htn := E.tn
  obtain ⟨p, hp⟩ : ∃ p : Fin n, p.val + 1 = E.t := ⟨⟨E.t - 1, by omega⟩, by show E.t - 1 + 1 = E.t; omega⟩
  have hpV : p ∈ E.V := (E.pV p (by omega)).mpr (by omega)
  have hpX : p ∈ X := (h.agr p (by omega)).mpr hpV
  have hpY : p ∉ Y := fun h1 => ((h.compl p).mp h1).2 hpX
  -- the colour of `X` has type A
  have hqV : q ∈ E.V := by
    cases hX with
    | A h1 _ _ _ hq =>
      rw [q_unique h h1]
      exact hq
    | B h1 _ _ _ _ => exact absurd ((Y_low h1 (by omega)).mp hpX) (E.dis p hpV)
    | @C X₁ Y₁ q₁ _ j h1 hq hr hj _ =>
      -- the complement of a chain vertex `S_j`, `j ≥ 1`, contains two consecutive positions
      have hroom := E.room ⟨_, _, _, h1, hq⟩
      have h2 := (mem_S_lt (by omega)).mp hpX
      obtain ⟨a, ha⟩ : ∃ a : Fin n, a.val + 2 * j + 1 = E.t :=
        ⟨⟨E.t - 2 * j - 1, by omega⟩, by show E.t - 2 * j - 1 + 2 * j + 1 = E.t; omega⟩
      obtain ⟨b, hb⟩ : ∃ b : Fin n, b.val + 2 * j = E.t := ⟨⟨E.t - 2 * j, by omega⟩, by show E.t - 2 * j + 2 * j = E.t; omega⟩
      have haY : a ∈ Y := (h.compl a).mpr ⟨E.lt_T (by omega), fun h3 => by
        have := (mem_S_lt (by omega)).mp h3
        omega⟩
      have hbY : b ∈ Y := (h.compl b).mpr ⟨E.lt_T (by omega), fun h3 => by
        have := (mem_S_lt (by omega)).mp h3
        omega⟩
      exact absurd hbY (not_mem_succ h.indY (show a.val + 1 = b.val by omega) haY)
  cases hY with
  | A h1 _ _ _ _ => exact hpY ((h1.agr p (by omega)).mpr hpV)
  | B h1 _ _ _ hq =>
    rw [X_eq h h1] at h1
    rw [← q_unique h h1] at hq
    exact E.dis q hqV hq
  | @C X₁ Y₁ q₁ _ j h1 hq hr hj _ =>
    have hj0 : j = 0 := by
      by_contra h2
      exact hpY (mem_S.mpr (Or.inr (Or.inl ⟨by omega, by omega, hpV⟩)))
    subst hj0
    rw [S_zero h1] at h
    rw [X_eq h h1] at h1
    rw [← q_unique h h1] at hq
    exact E.dis q hqV (E.next q hq)

/-- One end of a special edge has a colour in `D`. -/
theorem some_end {X Y : Finset (Fin n)} {q : Fin n} (h : E.Fl X Y q) : ∃ c, E.Col X c ∨ E.Col Y c := by
  have ht2 := E.t2
  have hge := flip_ge h
  have hqn := q.isLt
  have typed : ∀ a : Fin n, a.val + 2 = q.val → E.InVW a → ∃ c, E.Col X c ∨ E.Col Y c := by
    intro a ha haT
    obtain ⟨c, hc⟩ : ∃ c : Fin n, c.val + 1 = q.val := ⟨⟨q.val - 1, by omega⟩, by show q.val - 1 + 1 = q.val; omega⟩
    rcases h.mem with hq | hq
    · exact ⟨c, Or.inl (Col.A h ha haT hc hq)⟩
    · exact ⟨c, Or.inr (Col.B h ha haT hc hq)⟩
  rcases E.single X Y q h with hq | ⟨a, ha, haT⟩
  · by_cases hr : 2 ≤ E.r
    · have h1 : E.Col (E.S Y 0) ⟨E.t, by omega⟩ := Col.C h hq hr (by omega) rfl
      rw [S_zero h] at h1
      exact ⟨_, Or.inr h1⟩
    · obtain ⟨p, hp⟩ : ∃ p : Fin n, p.val + 1 = E.t := ⟨⟨E.t - 1, by omega⟩, by show E.t - 1 + 1 = E.t; omega⟩
      have hpT := E.lt_T (show p.val < E.t by omega)
      by_cases hr0 : E.r = 0
      · exact absurd hpT (flip_pred h (by omega))
      · exact typed p (by omega) hpT
  · exact typed a ha haT

/-- Two disjoint special vertices, other than `V` and `W`, form a special edge with a first flipped position. -/
theorem exists_flip {U U' : Finset (Fin n)} (hs : ∀ x ∈ U, E.InVW x) (hs' : ∀ x ∈ U', E.InVW x) (hd : ∀ x ∈ U, x ∉ U')
    (hUk : U.card = k) (hU'k : U'.card = k) (hU : CycIndep U) (hU' : CycIndep U') (h1 : ¬ (U = E.V ∧ U' = E.W))
    (h2 : ¬ (U = E.W ∧ U' = E.V)) : ∃ q, E.Fl U U' q ∨ E.Fl U' U q := by
  have ht2 := E.t2
  have htn := E.tn
  obtain ⟨p, hp⟩ : ∃ p : Fin n, p.val + 1 = E.t := ⟨⟨E.t - 1, by omega⟩, by show E.t - 1 + 1 = E.t; omega⟩
  have key : ∀ X Y : Finset (Fin n), (∀ x ∈ X, E.InVW x) → (∀ x ∈ Y, E.InVW x) → (∀ x ∈ X, x ∉ Y) → X.card = k → Y.card = k →
      CycIndep X → CycIndep Y → ¬ (X = E.V ∧ Y = E.W) → p ∈ X → ∃ q, E.Fl X Y q := by
    intro X Y hX hY hXY hXk hYk hXi hYi hne hpX
    have hun : X ∪ Y = E.V ∪ E.W := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        exact Finset.mem_union.mpr ((Finset.mem_union.mp hx).elim (hX x) (hY x))
      · rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr E.dis),
          Finset.card_union_of_disjoint (Finset.disjoint_left.mpr hXY), E.cardV, E.cardW, hXk, hYk]
    have hcov : ∀ x, E.InVW x → x ∈ X ∨ x ∈ Y := fun x hx => by
      have h3 : x ∈ X ∪ Y := by
        rw [hun]
        exact Finset.mem_union.mpr hx
      exact Finset.mem_union.mp h3
    have hcompl : ∀ x, x ∈ Y ↔ E.InVW x ∧ x ∉ X := fun x =>
      ⟨fun h3 => ⟨hY x h3, fun h4 => hXY x h4 h3⟩, fun h3 => (hcov x h3.1).resolve_left h3.2⟩
    have hagr : ∀ x : Fin n, x.val < E.t → (x ∈ X ↔ x ∈ E.V) := fun x hx => by
      rw [E.pV x hx]
      exact (alternate hXi hYi hXY htn (fun y hy => hcov y (E.lt_T hy))
        (fun y hy => by rwa [show y = p from Fin.ext (by omega)]) x hx).1
    have hex : ∃ x, ¬ (x ∈ X ↔ x ∈ E.V) := by
      by_contra hcon
      have hXV : X = E.V := by
        ext x
        by_contra h3
        exact hcon ⟨x, h3⟩
      refine hne ⟨hXV, ?_⟩
      ext x
      rw [hcompl, hXV]
      exact ⟨fun h3 => h3.1.resolve_left h3.2, fun h3 => ⟨Or.inr h3, fun h4 => E.dis x h4 h3⟩⟩
    obtain ⟨x, hx⟩ := hex
    obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image (Finset.univ.filter (fun x => ¬ (x ∈ X ↔ x ∈ E.V))) (fun x => x.val)
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
    have hq' := (Finset.mem_filter.mp hq).2
    have hqT : E.InVW q := by
      by_cases h3 : q ∈ X
      · exact hX q h3
      · by_contra h4
        exact hq' ⟨fun h5 => absurd h5 h3, fun h5 => absurd (Or.inl h5) h4⟩
    refine ⟨q, hX, hcompl, hXk, hYk, hXi, hYi, hagr, hqT, ?_, ?_⟩
    · constructor
      · intro h3
        exact hqT.resolve_left (fun h4 => hq' ⟨fun _ => h4, fun _ => h3⟩)
      · intro h3
        by_contra h4
        exact hq' ⟨fun h5 => absurd h5 h4, fun h5 => absurd h3 (E.dis q h5)⟩
    · intro y hy
      by_contra h3
      have h4 : q.val ≤ y.val := hmin y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h3⟩)
      omega
  have hd' : ∀ x ∈ U', x ∉ U := fun x hx hx' => hd x hx' hx
  have hpT : p ∈ U ∨ p ∈ U' := by
    have hun : U ∪ U' = E.V ∪ E.W := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        exact Finset.mem_union.mpr ((Finset.mem_union.mp hx).elim (hs x) (hs' x))
      · rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr E.dis),
          Finset.card_union_of_disjoint (Finset.disjoint_left.mpr hd), E.cardV, E.cardW, hUk, hU'k]
    have h3 : p ∈ U ∪ U' := by
      rw [hun]
      exact Finset.mem_union.mpr (E.lt_T (by omega))
    exact Finset.mem_union.mp h3
  rcases hpT with h3 | h3
  · obtain ⟨q, hq⟩ := key U U' hs hs' hd hUk hU'k hU hU' h1 h3
    exact ⟨q, Or.inl hq⟩
  · obtain ⟨q, hq⟩ := key U' U hs' hs hd' hU'k hUk hU' hU (fun h4 => h2 ⟨h4.2, h4.1⟩) h3
    exact ⟨q, Or.inr hq⟩

open Classical in
variable (E) in
/-- The colouring `f` of the proof of Theorem 4.4 (`none` is the special colour `s`). -/
noncomputable def colour (U : Finset (Fin n)) : Option (Fin n) :=
  if h : ∃ c, E.Col U c then some h.choose
  else if h' : ∃ c, c ∈ U ∧ ¬ E.InVW c ∧ ¬ ∃ Z, E.Col Z c ∧ ∀ x ∈ Z, x ∉ U then some h'.choose
  else none

theorem colour_spec (U : Finset (Fin n)) :
    (∃ c, E.colour U = some c ∧ (E.Col U c ∨ (c ∈ U ∧ ¬ E.InVW c ∧ ¬ ∃ Z, E.Col Z c ∧ ∀ x ∈ Z, x ∉ U))) ∨
      (E.colour U = none ∧ (¬ ∃ c, E.Col U c) ∧ ∀ c ∈ U, ¬ E.InVW c → ∃ Z, E.Col Z c ∧ ∀ x ∈ Z, x ∉ U) := by
  unfold colour
  by_cases h : ∃ c, E.Col U c
  · rw [dite_eq_left h]
    exact Or.inl ⟨_, rfl, Or.inl h.choose_spec⟩
  · rw [dite_eq_right h]
    by_cases h' : ∃ c, c ∈ U ∧ ¬ E.InVW c ∧ ¬ ∃ Z, E.Col Z c ∧ ∀ x ∈ Z, x ∉ U
    · rw [dite_eq_left h']
      exact Or.inl ⟨_, rfl, Or.inr h'.choose_spec⟩
    · rw [dite_eq_right h']
      refine Or.inr ⟨rfl, h, fun c hc hcD => ?_⟩
      by_contra h3
      exact h' ⟨c, hc, hcD, h3⟩

theorem colour_D {U : Finset (Fin n)} {c : Fin n} (h : E.colour U = some c) : ¬ E.InVW c := by
  rcases colour_spec (E := E) U with ⟨c', hc', h1⟩ | ⟨h1, _, _⟩
  · rw [hc'] at h
    rw [← Option.some_injective _ h]
    rcases h1 with h1 | h1
    · exact Col_D h1
    · exact h1.2.1
  · rw [h1] at h
    cases h

/-- `colour` is proper on `SG(n,k) - VW`. -/
theorem colour_proper {U U' : Finset (Fin n)} (hU : CycIndep U) (hU' : CycIndep U') (hUk : U.card = k) (hU'k : U'.card = k)
    (hd : ∀ x ∈ U, x ∉ U') (h1 : ¬ (U = E.V ∧ U' = E.W)) (h2 : ¬ (U = E.W ∧ U' = E.V)) : E.colour U ≠ E.colour U' := by
  intro he
  have htn := E.tn
  have hd' : ∀ x ∈ U', x ∉ U := fun x hx hx' => hd x hx' hx
  have hD : ∀ {U : Finset (Fin n)}, (¬ ∀ x ∈ U, E.InVW x) → ∃ c ∈ U, ¬ E.InVW c := fun {U} h3 => by
    by_contra h4
    exact h3 fun x hx => by
      by_contra h5
      exact h4 ⟨x, hx, h5⟩
  rcases colour_spec (E := E) U with ⟨c, hc, hcU⟩ | ⟨hc, hno, hbl⟩ <;>
    rcases colour_spec (E := E) U' with ⟨c', hc', hcU'⟩ | ⟨hc', hno', hbl'⟩
  · -- the same colour in `D`
    rw [hc, hc'] at he
    obtain rfl : c = c' := Option.some_injective _ he
    rcases hcU with hA | ⟨h3, _, h5⟩ <;> rcases hcU' with hB | ⟨h3', _, h5'⟩
    · obtain ⟨q, hq | hq⟩ := exists_flip (Col_sub hA) (Col_sub hB) hd hUk hU'k hU hU' h1 h2
      · exact not_both hq hA hB
      · exact not_both hq hB hA
    · exact h5' ⟨U, hA, hd⟩
    · exact h5 ⟨U', hB, hd'⟩
    · exact hd c h3 h3'
  · rw [hc, hc'] at he
    cases he
  · rw [hc, hc'] at he
    cases he
  · -- both have the special colour
    by_cases hs : ∀ x ∈ U, E.InVW x <;> by_cases hs' : ∀ x ∈ U', E.InVW x
    · obtain ⟨q, hq | hq⟩ := exists_flip hs hs' hd hUk hU'k hU hU' h1 h2
      · obtain ⟨c, h3 | h3⟩ := some_end hq
        · exact hno ⟨c, h3⟩
        · exact hno' ⟨c, h3⟩
      · obtain ⟨c, h3 | h3⟩ := some_end hq
        · exact hno' ⟨c, h3⟩
        · exact hno ⟨c, h3⟩
    · exact hno (col_of_stuck ⟨hU', hU'k, hD hs', hbl'⟩ hs hUk hU hd)
    · exact hno' (col_of_stuck ⟨hU, hUk, hD hs, hbl⟩ hs' hU'k hU' hd')
    · have hst : E.Stuck U := ⟨hU, hUk, hD hs, hbl⟩
      have hst' : E.Stuck U' := ⟨hU', hU'k, hD hs', hbl'⟩
      obtain ⟨hr, hroom, -⟩ := stuck_cases hst
      obtain ⟨v, hv⟩ : ∃ v : Fin n, v.val + 2 * E.r = E.t + 1 :=
        ⟨⟨E.t + 1 - 2 * E.r, by omega⟩, by show E.t + 1 - 2 * E.r + 2 * E.r = E.t + 1; omega⟩
      exact hd v (stuck_common hst hv) (stuck_common hst' hv)

/-- The colouring, as a colouring of `SG(n,k) - VW` with `n - 2k + 1` colours. -/
theorem colorable (E : CEdge n k) (V W : SGVert n k) (hEV : E.V = V.1) (hEW : E.W = W.1) :
    ((SG n k).deleteEdges {s(V, W)}).Colorable (n - 2 * k + 1) := by
  -- the colours: `s` and the elements of `D`
  let D : Finset (Fin n) := Finset.univ \ (E.V ∪ E.W)
  have hD : ∀ U : Finset (Fin n), ∀ c ∈ E.colour U, c ∈ D := by
    intro U c hc
    have hcD := colour_D (E := E) hc
    simp only [D, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and]
    exact hcD
  have hDcard : D.card = n - 2 * k := by
    simp only [D]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr E.dis), E.cardV, E.cardW,
      Finset.card_univ, Fintype.card_fin]
    omega
  have hcard : Fintype.card (Option D) = n - 2 * k + 1 := by
    rw [Fintype.card_option, Fintype.card_coe, hDcard]
  rw [← hcard]
  refine (SimpleGraph.Coloring.mk (fun U => (E.colour U.1).pmap (fun c hc => (⟨c, hc⟩ : D)) (hD _)) ?_).colorable
  intro U U' hUU'
  rw [SimpleGraph.deleteEdges_adj] at hUU'
  obtain ⟨⟨hne, hd⟩, hnot⟩ := hUU'
  have hnot' : s(U, U') ≠ s(V, W) := fun h => hnot (Set.mem_singleton_iff.mpr h)
  intro h
  have h' := pmap_subtype_inj _ _ h
  refine colour_proper (E := E) U.2.2 U'.2.2 U.2.1 U'.2.1 (fun x hx hx' => Finset.disjoint_left.mp hd hx hx') ?_ ?_ h'
  · rintro ⟨h1, h2⟩
    exact hnot' (by rw [show U = V from Subtype.ext (h1.trans hEV), show U' = W from Subtype.ext (h2.trans hEW)])
  · rintro ⟨h1, h2⟩
    exact hnot' (by rw [show U = W from Subtype.ext (h1.trans hEW), show U' = V from Subtype.ext (h2.trans hEV), Sym2.eq_swap])

end CEdge

end SGCrit.Shape
