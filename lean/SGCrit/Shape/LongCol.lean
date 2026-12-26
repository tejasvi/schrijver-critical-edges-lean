import SGCrit.Shape.LongKey

/-!
# The colouring for `stmt_long`

The colouring of Section 3 of the note, for an edge as in `SGCrit.Shape.LongKey`. The definitions and proofs are those of `SGCrit.Special`
and `SGCrit.Colouring`, which do not use that the end `V` is regular; only the key lemma is replaced by `LEdge.key`. -/

namespace SGCrit.Shape

namespace LEdge

variable {n k : ℕ} (E : LEdge n k)

include E in
theorem k_pos : 0 < k := by
  rw [← E.cardV]
  exact Finset.card_pos.mpr ⟨E.z, E.z_mem⟩

theorem card_VW : (E.V ∪ E.W).card = 2 * k := by
  rw [Finset.card_union_of_disjoint E.disj, E.cardV, E.cardW]
  omega

/-- `X` and `Y` are disjoint special vertices, i.e. vertices of `SG(n,k)` contained in `V ∪ W`. -/
structure IsSpecialEdge (X Y : Finset (Fin n)) : Prop where
  subX : X ⊆ E.V ∪ E.W
  subY : Y ⊆ E.V ∪ E.W
  disj : Disjoint X Y
  cardX : X.card = k
  cardY : Y.card = k
  indX : CycIndep X
  indY : CycIndep Y

theorem special_symm {X Y : Finset (Fin n)} (h : E.IsSpecialEdge X Y) : E.IsSpecialEdge Y X :=
  ⟨h.subY, h.subX, h.disj.symm, h.cardY, h.cardX, h.indY, h.indX⟩

theorem special_union {X Y : Finset (Fin n)} (h : E.IsSpecialEdge X Y) : X ∪ Y = E.V ∪ E.W := by
  apply Finset.eq_of_subset_of_card_le (Finset.union_subset h.subX h.subY)
  rw [E.card_VW, Finset.card_union_of_disjoint h.disj, h.cardX, h.cardY]
  omega

theorem special_eq_sdiff {X Y : Finset (Fin n)} (h : E.IsSpecialEdge X Y) : Y = (E.V ∪ E.W) \ X := by
  rw [← E.special_union h]
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union]
  constructor
  · intro hy
    exact ⟨Or.inr hy, fun hx => Finset.disjoint_left.mp h.disj hx hy⟩
  · rintro ⟨hx | hy, hnx⟩
    · exact absurd hx hnx
    · exact hy

/-- The symmetric difference `X Δ V`. -/
def dif (X : Finset (Fin n)) : Finset (Fin n) := (X \ E.V) ∪ (E.V \ X)

theorem mem_dif {X : Finset (Fin n)} {x : Fin n} : x ∈ E.dif X ↔ ¬ (x ∈ X ↔ x ∈ E.V) := by
  unfold dif
  rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff]
  tauto

/-- `Z = Z_e` and `c = c_e` for a special edge `e = {X, Y} ≠ {V, W}`. Here `X` is the end containing the first
position `0` (the note's `1`) and `c + 1 = min (X Δ V)`; this minimum is `min Q_e` by the remark after the
definition of `c_e` in Section 2 of the note (components are not formalised here). `Z = X` if `c` has type A
(`c + 1 ∈ V`) and `Z = Y` if `c` has type B. -/
def IsZe (Z : Finset (Fin n)) (c : Fin n) : Prop :=
  ∃ X Y : Finset (Fin n), E.IsSpecialEdge X Y ∧ E.z ∈ X ∧ X ≠ E.V ∧
    cycSucc c ∈ E.dif X ∧ (∀ x ∈ E.dif X, (cycSucc c).val ≤ x.val) ∧
    Z = if cycSucc c ∈ E.V then X else Y

/-- (P1), (P3): `c_e ∈ D`, `c_e + 1 ∉ Z_e`, and `Z_e` agrees with `V` (type A) or `W` (type B) before
`c_e`. -/
theorem isZe_spec {Z : Finset (Fin n)} {c : Fin n} (h : E.IsZe Z c) :
    E.InD c ∧ Z ⊆ E.V ∪ E.W ∧ Z.card = k ∧ cycSucc c ∉ Z ∧ c.val + 1 < n ∧
      ∀ x : Fin n, x.val < c.val → (x ∈ Z ↔ x ∈ E.base c) := by
  obtain ⟨X, Y, hs, hzX, -, hm, hmin, rfl⟩ := h
  have hU := E.special_union hs
  have hmz : cycSucc c ≠ E.z := by
    intro h
    rw [h] at hm
    exact (E.mem_dif.mp hm) ⟨fun _ => E.z_mem, fun _ => hzX⟩
  have hcn : c.val + 1 < n := by
    by_contra hcn
    have h1 : (cycSucc c).val = 0 := cycSucc_val_of_eq (by have := c.isLt; omega)
    exact hmz (E.eq_z h1)
  have hsv : (cycSucc c).val = c.val + 1 := cycSucc_val_of_lt hcn
  have hagree : ∀ x : Fin n, x.val < (cycSucc c).val → (x ∈ X ↔ x ∈ E.V) := by
    intro x hx
    by_contra hne
    have := hmin x (E.mem_dif.mpr hne)
    omega
  have hcX : c ∈ X ↔ c ∈ E.V := hagree c (by omega)
  have hmd := E.mem_dif.mp hm
  have hcD : E.InD c := by
    by_cases hmX : cycSucc c ∈ X
    · have hmV : cycSucc c ∉ E.V := fun h => hmd ⟨fun _ => h, fun _ => hmX⟩
      have hmW : cycSucc c ∈ E.W := by
        rcases Finset.mem_union.mp (hs.subX hmX) with h | h
        · exact absurd h hmV
        · exact h
      exact ⟨fun hcV => hs.indX c (hcX.mpr hcV) hmX, fun hcW => E.indW c hcW hmW⟩
    · have hmV : cycSucc c ∈ E.V := by
        by_contra h
        exact hmd ⟨fun h' => absurd h' hmX, fun h' => absurd h' h⟩
      refine ⟨fun hcV => E.indV c hcV hmV, fun hcW => ?_⟩
      have hcnX : c ∉ X := fun h => E.not_W_of_V (hcX.mp h) hcW
      have hcY : c ∈ Y := by
        have : c ∈ X ∪ Y := by
          rw [hU]
          exact Finset.mem_union_right _ hcW
        rcases Finset.mem_union.mp this with h | h
        · exact absurd h hcnX
        · exact h
      have hmY : cycSucc c ∈ Y := by
        have : cycSucc c ∈ X ∪ Y := by
          rw [hU]
          exact Finset.mem_union_left _ hmV
        rcases Finset.mem_union.mp this with h | h
        · exact absurd h hmX
        · exact h
      exact hs.indY c hcY hmY
  refine ⟨hcD, ?_, ?_, ?_, hcn, ?_⟩
  · split_ifs
    · exact hs.subX
    · exact hs.subY
  · split_ifs
    · exact hs.cardX
    · exact hs.cardY
  · split_ifs with hmV
    · intro hmX
      exact hmd ⟨fun _ => hmV, fun _ => hmX⟩
    · intro hmY
      have hmX : cycSucc c ∈ X := by
        by_contra hmX
        exact hmd ⟨fun h => absurd h hmX, fun h => absurd h hmV⟩
      exact Finset.disjoint_left.mp hs.disj hmX hmY
  · intro x hx
    have hxm : x.val < (cycSucc c).val := by omega
    unfold base
    split_ifs with hmV
    · exact hagree x hxm
    · constructor
      · intro hxY
        have hxX : x ∉ X := fun h => Finset.disjoint_left.mp hs.disj h hxY
        have hxV : x ∉ E.V := fun h => hxX ((hagree x hxm).mpr h)
        rcases Finset.mem_union.mp (hs.subY hxY) with h | h
        · exact absurd h hxV
        · exact h
      · intro hxW
        have hxV : x ∉ E.V := E.not_V_of_W hxW
        have hxX : x ∉ X := fun h => hxV ((hagree x hxm).mp h)
        have : x ∈ X ∪ Y := by
          rw [hU]
          exact Finset.mem_union_right _ hxW
        rcases Finset.mem_union.mp this with h | h
        · exact absurd h hxX
        · exact h

/-- A recoloured vertex `Z_e` that is disjoint from `U` blocks `c_e` for `U` in the sense of `Blocks`. -/
theorem isZe_blocks {Z U : Finset (Fin n)} {c : Fin n} (h : E.IsZe Z c) (hZU : Disjoint Z U) :
    E.Blocks Z U c := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := E.isZe_spec h
  unfold Blocks
  exact ⟨h1, h2, hZU, h3, h4, h5⟩

/-- `Z_e` and `c_e` are determined by the special edge `e`. -/
theorem isZe_unique {Z Z' : Finset (Fin n)} {c c' : Fin n} (h : E.IsZe Z c) (h' : E.IsZe Z' c')
    (hZZ' : Z' = Z ∨ Z' = (E.V ∪ E.W) \ Z) : Z' = Z ∧ c' = c := by
  obtain ⟨X, Y, hs, hzX, -, hm, hmin, hZ⟩ := h
  obtain ⟨X', Y', hs', hzX', -, hm', hmin', hZ'⟩ := h'
  have hZXY : Z = X ∨ Z = Y := by
    rw [hZ]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hZ'XY : Z' = X ∨ Z' = Y := by
    rcases hZZ' with h1 | h1 <;> rcases hZXY with h2 | h2
    · exact Or.inl (h1.trans h2)
    · exact Or.inr (h1.trans h2)
    · right
      rw [h1, h2]
      exact (E.special_eq_sdiff hs).symm
    · left
      rw [h1, h2]
      exact (E.special_eq_sdiff (E.special_symm hs)).symm
  have hzY : E.z ∉ Y := fun h => Finset.disjoint_left.mp hs.disj hzX h
  have hZ'XY' : Z' = X' ∨ Z' = Y' := by
    rw [hZ']
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hXX : X' = X := by
    rcases hZ'XY' with h1 | h1
    · rcases hZ'XY with h2 | h2
      · exact h1.symm.trans h2
      · exact absurd ((h1.symm.trans h2) ▸ hzX') hzY
    · have hX' : X' = (E.V ∪ E.W) \ Y' := E.special_eq_sdiff (E.special_symm hs')
      rcases hZ'XY with h2 | h2
      · exfalso
        rw [← h1, h2, ← E.special_eq_sdiff hs] at hX'
        exact hzY (hX' ▸ hzX')
      · rw [hX', ← h1, h2, ← E.special_eq_sdiff (E.special_symm hs)]
  have hYY : Y' = Y := by
    rw [E.special_eq_sdiff hs', E.special_eq_sdiff hs, hXX]
  subst hXX hYY
  have hcc : c' = c := by
    apply cycSucc_injective
    apply Fin.ext
    have h1 := hmin _ hm'
    have h2 := hmin' _ hm
    omega
  subst hcc
  exact ⟨hZ'.trans hZ.symm, rfl⟩

theorem isZe_c_unique {Z : Finset (Fin n)} {c c' : Fin n} (h : E.IsZe Z c) (h' : E.IsZe Z c') :
    c' = c :=
  (E.isZe_unique h h' (Or.inl rfl)).2

/-- The other end of the special edge of `Z_e` is not a recoloured vertex. -/
theorem isZe_compl {Z : Finset (Fin n)} {c c' : Fin n} (h : E.IsZe Z c) :
    ¬ E.IsZe ((E.V ∪ E.W) \ Z) c' := by
  intro h'
  have heq := (E.isZe_unique h h' (Or.inr rfl)).1
  have hZpos : 0 < Z.card := by
    rw [(E.isZe_spec h).2.2.1]
    exact E.k_pos
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hZpos
  have hx' : x ∈ (E.V ∪ E.W) \ Z := by
    rw [heq]
    exact hx
  exact (Finset.mem_sdiff.mp hx').2 hx

/-- Every special edge `{U, U'} ≠ {V, W}` has a recoloured end. -/
theorem exists_isZe {U U' : Finset (Fin n)} (hs : E.IsSpecialEdge U U')
    (hne1 : ¬ (U = E.V ∧ U' = E.W)) (hne2 : ¬ (U = E.W ∧ U' = E.V)) :
    (∃ c, E.IsZe U c) ∨ (∃ c, E.IsZe U' c) := by
  have step : ∀ X Y, E.IsSpecialEdge X Y → E.z ∈ X → X ≠ E.V →
      ∃ c, E.IsZe (if cycSucc c ∈ E.V then X else Y) c := by
    intro X Y hXY hzX hXV
    have hne : (E.dif X).Nonempty := by
      by_contra hemp
      apply hXV
      ext x
      by_contra hx
      exact hemp ⟨x, E.mem_dif.mpr hx⟩
    refine ⟨cycPred ((E.dif X).min' hne), X, Y, hXY, hzX, hXV, ?_, ?_, rfl⟩
    · rw [cycSucc_cycPred]
      exact Finset.min'_mem _ _
    · intro x hx
      rw [cycSucc_cycPred]
      exact Fin.le_def.mp (Finset.min'_le _ x hx)
  have hVW : (E.V ∪ E.W) \ E.V = E.W := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h1 h2
      · exact h1
    · intro hx
      exact ⟨Or.inr hx, E.not_V_of_W hx⟩
  have hz : E.z ∈ U ∪ U' := by
    rw [E.special_union hs]
    exact Finset.mem_union_left _ E.z_mem
  rcases Finset.mem_union.mp hz with hzU | hzU'
  · have hUV : U ≠ E.V := by
      intro h
      apply hne1
      refine ⟨h, ?_⟩
      rw [E.special_eq_sdiff hs, h, hVW]
    obtain ⟨c, hc⟩ := step U U' hs hzU hUV
    split_ifs at hc
    · exact Or.inl ⟨c, hc⟩
    · exact Or.inr ⟨c, hc⟩
  · have hU'V : U' ≠ E.V := by
      intro h
      apply hne2
      refine ⟨?_, h⟩
      rw [E.special_eq_sdiff (E.special_symm hs), h, hVW]
    obtain ⟨c, hc⟩ := step U' U (E.special_symm hs) hzU' hU'V
    split_ifs at hc
    · exact Or.inr ⟨c, hc⟩
    · exact Or.inl ⟨c, hc⟩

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

/-- If `U` meets `D`, then `f(U)` is an element of `U ∩ D` that is not blocked for `U` (`LEdge.key`). -/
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

/-- `f` is proper on `SG(n,k) - VW`. -/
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

/-- A map from the subsets of `Fin n` to the colours `s` and `D` that is proper on `SG(n,k) - VW`. -/
theorem exists_colouring :
    ∃ col : Finset (Fin n) → Option (Fin n),
      (∀ U c, col U = some c → E.InD c) ∧
      ∀ U U', CycIndep U → CycIndep U' → U.card = k → U'.card = k → Disjoint U U' →
        ¬ (U = E.V ∧ U' = E.W) → ¬ (U = E.W ∧ U' = E.V) → col U ≠ col U' :=
  ⟨E.colour, fun _ _ h => E.colour_mem_D h,
    fun _ _ hU hU' hUk hU'k hd h1 h2 => E.colour_proper hU hU' hUk hU'k hd h1 h2⟩

end LEdge

end SGCrit.Shape
