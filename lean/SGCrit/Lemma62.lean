import SGCrit.Arc6
import SGCrit.Spec3

/-!
# Lemma 6.2 (Section 6 of the note)

After a rotation, `D = {0, 1, b, b+1}`: the run `{a, a+1}` of the note is `{0, 1}`, the component `Q` is
`2, ..., b-1` and the component `P` ending at `a - 1 = n - 1` is `b+2, ..., n-1`. Exchanging `V` and `W` if
necessary, `n - 1 ∈ W`; then `n - 2 ∈ V`, `n - 3 ∈ W`, and `2 ∈ V` by interlacing. The only special edge other
than `{V, W}` is `{X, Y}`, obtained by flipping `Q`, with `Y = (W ∩ P) ∪ (V ∩ Q) ∋ n - 1, 2`. Put
`S* = (X \ {n-2}) ∪ {n-1}` and `U_a = (Y \ {n-1}) ∪ {0}`. The colouring (`col62`): `X ↦ 0`, `S* ↦ 1`, `U_a` and
the other special vertices `↦ s`, and every other vertex `U` receives an element of `U ∩ D` that is not blocked,
where `0` is blocked if `U ∩ X = ∅` and `1` is blocked if `U ∩ S* = ∅`.

`lemma62 : stmt_lemma62`.
-/

namespace SGCrit

variable {n k : ℕ}

open Classical in
/-- The colouring of the proof of Lemma 6.2 (`none` is the special colour `s`). -/
noncomputable def col62 (V W : SGVert n k) (X S Ua : Finset (Fin n)) (z0 z1 : Fin n) (U : SGVert n k) :
    Option (Fin n) :=
  if U.1 = X then some z0
  else if U.1 = S then some z1
  else if U.1 = Ua then none
  else if U.1 ⊆ V.1 ∪ W.1 then none
  else if h : ∃ x, x ∈ U.1 ∧ x ∉ V.1 ∪ W.1 ∧ (x = z0 → ¬ Disjoint U.1 X) ∧ (x = z1 → ¬ Disjoint U.1 S) then
    some h.choose
  else none

section col62

variable {V W U : SGVert n k} {X S Ua : Finset (Fin n)} {z0 z1 : Fin n}

theorem col62_X (h : U.1 = X) : col62 V W X S Ua z0 z1 U = some z0 := by
  unfold col62
  rw [ite_eq_left h]

theorem col62_S (h1 : U.1 ≠ X) (h2 : U.1 = S) : col62 V W X S Ua z0 z1 U = some z1 := by
  unfold col62
  rw [ite_eq_right h1, ite_eq_left h2]

theorem col62_Ua (h1 : U.1 ≠ X) (h2 : U.1 ≠ S) (h3 : U.1 = Ua) : col62 V W X S Ua z0 z1 U = none := by
  unfold col62
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]

theorem col62_sp (h1 : U.1 ≠ X) (h2 : U.1 ≠ S) (h3 : U.1 ≠ Ua) (h4 : U.1 ⊆ V.1 ∪ W.1) :
    col62 V W X S Ua z0 z1 U = none := by
  unfold col62
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]

theorem col62_N (h1 : U.1 ≠ X) (h2 : U.1 ≠ S) (h3 : U.1 ≠ Ua) (h4 : ¬ U.1 ⊆ V.1 ∪ W.1)
    (hex : ∃ x, x ∈ U.1 ∧ x ∉ V.1 ∪ W.1 ∧ (x = z0 → ¬ Disjoint U.1 X) ∧ (x = z1 → ¬ Disjoint U.1 S)) :
    ∃ x, x ∈ U.1 ∧ x ∉ V.1 ∪ W.1 ∧ (x = z0 → ¬ Disjoint U.1 X) ∧ (x = z1 → ¬ Disjoint U.1 S) ∧
      col62 V W X S Ua z0 z1 U = some x := by
  refine ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2.1, hex.choose_spec.2.2.1, hex.choose_spec.2.2.2, ?_⟩
  unfold col62
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, dite_eq_left hex]

end col62

/-- Lemma 6.2 when `n - 1 ∈ W`. -/
theorem lemma62_W (hn : n = 2 * k + 4) (V W : SGVert n k) (b : ℕ) (hadj : (SG n k).Adj V W)
    (hint : Interlacing V.1 W.1)
    (hD : ∀ x : Fin n, x ∉ V.1 ∪ W.1 ↔ (x.val = 0 ∨ x.val = 1 ∨ x.val = b ∨ x.val = b + 1))
    (hb : 3 ≤ b) (hQ : (b - 2) % 2 = 0) (hP : (n - b - 2) % 2 = 0) (hP4 : 4 ≤ n - b - 2)
    (hlast : ∀ x : Fin n, x.val = n - 1 → x ∈ W.1) :
    ((SG n k).deleteEdges {s(V, W)}).Colorable 5 := by
  obtain ⟨hVW, hd⟩ := hadj
  have hfive : n - 2 * k + 1 = 5 := by omega
  rw [← hfive]
  have mVW : ∀ x : Fin n, x ∈ V.1 ∪ W.1 ↔ ¬ (x.val = 0 ∨ x.val = 1 ∨ x.val = b ∨ x.val = b + 1) := fun x => by
    rw [← hD x, Classical.not_not]
  -- the positions used below
  obtain ⟨z0, hz0⟩ : ∃ x : Fin n, x.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨z1, hz1⟩ : ∃ x : Fin n, x.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
  obtain ⟨q2, hq2⟩ : ∃ x : Fin n, x.val = 2 := ⟨⟨2, by omega⟩, rfl⟩
  obtain ⟨p1, hp1⟩ : ∃ x : Fin n, x.val = n - 1 := ⟨⟨n - 1, by omega⟩, rfl⟩
  obtain ⟨p2, hp2⟩ : ∃ x : Fin n, x.val = n - 2 := ⟨⟨n - 2, by omega⟩, rfl⟩
  obtain ⟨p3, hp3⟩ : ∃ x : Fin n, x.val = n - 3 := ⟨⟨n - 3, by omega⟩, rfl⟩
  have s_p1 : cycSucc p1 = z0 := Fin.ext (by rw [cycSucc_val_of_eq (by omega), hz0])
  have s_z0 : cycSucc z0 = z1 := Fin.ext (by rw [cycSucc_val_of_lt (by omega), hz0, hz1])
  have s_z1 : cycSucc z1 = q2 := Fin.ext (by rw [cycSucc_val_of_lt (by omega), hz1, hq2])
  have s_p2 : cycSucc p2 = p1 := Fin.ext (by rw [cycSucc_val_of_lt (by omega), hp2, hp1]; omega)
  have s_p3 : cycSucc p3 = p2 := Fin.ext (by rw [cycSucc_val_of_lt (by omega), hp3, hp2]; omega)
  have z0D : z0 ∉ V.1 ∪ W.1 := (hD z0).mpr (Or.inl hz0)
  have z1D : z1 ∉ V.1 ∪ W.1 := (hD z1).mpr (Or.inr (Or.inl hz1))
  have q2in : q2 ∈ V.1 ∪ W.1 := (mVW q2).mpr (by omega)
  have p1in : p1 ∈ V.1 ∪ W.1 := (mVW p1).mpr (by omega)
  have p2in : p2 ∈ V.1 ∪ W.1 := (mVW p2).mpr (by omega)
  have p3in : p3 ∈ V.1 ∪ W.1 := (mVW p3).mpr (by omega)
  -- the types of `n - 1`, `n - 2`, `n - 3` and `2`
  have p1W : p1 ∈ W.1 := hlast p1 hp1
  have p1V : p1 ∉ V.1 := fun h => Finset.disjoint_left.mp hd h p1W
  have p2V : p2 ∈ V.1 := by
    have := (succ_mem_V_iff (V := V) (W := W) p2in (by rw [s_p2]; exact p1in))
    rw [s_p2] at this
    by_contra h
    exact p1V (this.mpr h)
  have p2W : p2 ∉ W.1 := fun h => Finset.disjoint_left.mp hd p2V h
  have p3W : p3 ∈ W.1 := by
    have e := (succ_mem_V_iff (V := V) (W := W) p3in (by rw [s_p3]; exact p2in))
    rw [s_p3] at e
    have hp3V : p3 ∉ V.1 := e.mp p2V
    rcases Finset.mem_union.mp p3in with h | h
    · exact absurd h hp3V
    · exact h
  have q2V : q2 ∈ V.1 :=
    (hint.alt_run01 (by omega) hp1 hq2 (fun x hx => (hD x).mpr (Or.inl hx))
      (fun x hx => (hD x).mpr (Or.inr (Or.inl hx))) q2in).2 p1W
  -- the special edge `{X, Y}` obtained by flipping `Q`
  set Q : Finset (Fin n) := arcSet 1 b with hQdef
  set X : Finset (Fin n) := flipL V.1 W.1 Q with hXdef
  set Y : Finset (Fin n) := flipL W.1 V.1 Q with hYdef
  have hinQ : ∀ x : Fin n, 1 < x.val → x.val < b → x ∈ V.1 ∪ W.1 := fun x h1 h2 => (mVW x).mpr (by omega)
  have hinP : ∀ x : Fin n, b + 1 < x.val → x.val < n → x ∈ V.1 ∪ W.1 := fun x h1 h2 => (mVW x).mpr (by omega)
  have hXY : IsSpecialPair k V.1 W.1 X Y :=
    flip_special hd (lo := 1) (hi := b) (by omega) (by omega) hinQ (fun x hx => (hD x).mpr (by omega))
      (fun x hx => (hD x).mpr (by have := x.isLt; omega))
  have mQ : ∀ x : Fin n, x ∈ Q ↔ 1 < x.val ∧ x.val < b := fun x => mem_arcSet
  have p1Y : p1 ∈ Y := by
    rw [hYdef, mem_flipL]
    exact Or.inl ⟨p1W, by rw [mQ]; omega⟩
  have p1X : p1 ∉ X := by
    rw [hXdef, mem_flipL]
    rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact p1V h
    · rw [mQ] at h
      omega
  have p2X : p2 ∈ X := by
    rw [hXdef, mem_flipL]
    exact Or.inl ⟨p2V, by rw [mQ]; omega⟩
  have p2Y : p2 ∉ Y := by
    rw [hYdef, mem_flipL]
    rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact p2W h
    · rw [mQ] at h
      omega
  have p3Y : p3 ∈ Y := by
    rw [hYdef, mem_flipL]
    exact Or.inl ⟨p3W, by rw [mQ]; omega⟩
  have q2Y : q2 ∈ Y := by
    rw [hYdef, mem_flipL]
    exact Or.inr ⟨q2V, by rw [mQ]; omega⟩
  have hXs : X ⊆ V.1 ∪ W.1 := hXY.1
  have hYs : Y ⊆ V.1 ∪ W.1 := hXY.2.1
  have hYmem : ∀ x, x ∈ Y ↔ x ∈ V.1 ∪ W.1 ∧ x ∉ X := fun x => hXY.mem_right V.2.1 W.2.1 hd
  have hXk : X.card = k := hXY.2.2.2.1
  have hYk : Y.card = k := hXY.2.2.2.2.1
  -- every special edge is `{V, W}` or `{X, Y}`
  have honly : ∀ X' Y' : Finset (Fin n), IsSpecialPair k V.1 W.1 X' Y' →
      X' = V.1 ∨ X' = W.1 ∨ X' = X ∨ X' = Y := by
    intro X' Y' hs
    have hX' : X' ⊆ V.1 ∪ W.1 := hs.1
    have cQ := agr_arc hd hs (lo := 1) (hi := b) hinQ q2 (by omega)
    obtain ⟨f2, hf2⟩ : ∃ x : Fin n, x.val = b + 2 := ⟨⟨b + 2, by omega⟩, rfl⟩
    have cP := agr_arc hd hs (lo := b + 1) (hi := n) hinP f2 (by omega)
    have pos : ∀ x : Fin n, x ∈ V.1 ∪ W.1 → (1 < x.val ∧ x.val < b) ∨ (b + 1 < x.val ∧ x.val < n) := by
      intro x hx
      have := (mVW x).mp hx
      have := x.isLt
      omega
    by_cases bQ : (q2 ∈ X' ↔ q2 ∈ V.1) <;> by_cases bP : (f2 ∈ X' ↔ f2 ∈ V.1)
    · left
      refine eq_V_of hX' (fun x hx => ?_)
      rcases pos x hx with h | h
      · exact (cQ x h.1 h.2).mpr bQ
      · exact (cP x h.1 h.2).mpr bP
    · right; right; right
      refine eq_flip'_of hd hX' (fun x hx => ?_)
      rw [mQ]
      rcases pos x hx with h | h
      · exact iff_of_true ((cQ x h.1 h.2).mpr bQ) h
      · exact iff_of_false (fun h' => bP ((cP x h.1 h.2).mp h')) (by omega)
    · right; right; left
      refine eq_flip_of hd hX' (fun x hx => ?_)
      rw [mQ]
      rcases pos x hx with h | h
      · exact iff_of_false (fun h' => bQ ((cQ x h.1 h.2).mp h')) (by omega)
      · exact iff_of_true ((cP x h.1 h.2).mpr bP) (by omega)
    · right; left
      refine eq_W_of hd hX' (fun x hx h' => ?_)
      rcases pos x hx with h | h
      · exact bQ ((cQ x h.1 h.2).mp h')
      · exact bP ((cP x h.1 h.2).mp h')
  -- the vertices `S*` and `U_a`
  set S : Finset (Fin n) := insert p1 (X.erase p2) with hSdef
  set Ua : Finset (Fin n) := insert z0 (Y.erase p1) with hUadef
  have p1_ne_p2 : p1 ≠ p2 := fun h => by have := congrArg Fin.val h; omega
  have hp1S : p1 ∉ X.erase p2 := fun h => p1X (Finset.mem_of_mem_erase h)
  have hz0Ua : z0 ∉ Y.erase p1 := fun h => z0D (hYs (Finset.mem_of_mem_erase h))
  have hSk : S.card = k := by
    rw [hSdef, Finset.card_insert_of_notMem hp1S, Finset.card_erase_of_mem p2X, hXk]
    have : 1 ≤ k := by omega
    omega
  have hUak : Ua.card = k := by
    rw [hUadef, Finset.card_insert_of_notMem hz0Ua, Finset.card_erase_of_mem p1Y, hYk]
    have : 1 ≤ k := by omega
    omega
  have hSs : S ⊆ V.1 ∪ W.1 := by
    intro x hx
    rw [hSdef, Finset.mem_insert] at hx
    rcases hx with h | h
    · rw [h]
      exact p1in
    · exact hXs (Finset.mem_of_mem_erase h)
  have hSind : CycIndep S := by
    intro x hx hx'
    rw [hSdef, Finset.mem_insert] at hx hx'
    rcases hx with h | h
    · rw [h, s_p1] at hx'
      rcases hx' with h' | h'
      · have := congrArg Fin.val h'
        omega
      · exact z0D (hXs (Finset.mem_of_mem_erase h'))
    · obtain ⟨hxp2, hxX⟩ := Finset.mem_erase.mp h
      rcases hx' with h' | h'
      · rw [← s_p2] at h'
        exact hxp2 (cycSucc_injective h')
      · exact hXY.2.2.2.2.2.1 x hxX (Finset.mem_of_mem_erase h')
  have hUaind : CycIndep Ua := by
    intro x hx hx'
    rw [hUadef, Finset.mem_insert] at hx hx'
    rcases hx with h | h
    · rw [h, s_z0] at hx'
      rcases hx' with h' | h'
      · have := congrArg Fin.val h'
        omega
      · exact z1D (hYs (Finset.mem_of_mem_erase h'))
    · obtain ⟨hxp1, hxY⟩ := Finset.mem_erase.mp h
      rcases hx' with h' | h'
      · rw [← s_p1] at h'
        exact hxp1 (cycSucc_injective h')
      · exact hXY.2.2.2.2.2.2 x hxY (Finset.mem_of_mem_erase h')
  have hUa_ne : ∀ T : Finset (Fin n), T ⊆ V.1 ∪ W.1 → T ≠ Ua := fun T hT h => by
    have : z0 ∈ T := by
      rw [h, hUadef]
      exact Finset.mem_insert_self _ _
    exact z0D (hT this)
  have hXS : X ≠ S := fun h => by
    have : p1 ∈ X := by
      rw [h, hSdef]
      exact Finset.mem_insert_self _ _
    exact p1X this
  -- a special vertex disjoint from `U_a` is `X` or `S*`
  have hdisjUa : ∀ Z : Finset (Fin n), Z ⊆ V.1 ∪ W.1 → Z.card = k → CycIndep Z → Disjoint Z Ua →
      Z = X ∨ Z = S := by
    intro Z hZ hZk hZi hZd
    have hsub : Z ⊆ insert p1 X := by
      intro z hz
      rw [Finset.mem_insert]
      by_cases hzX : z ∈ X
      · exact Or.inr hzX
      · left
        have hzY : z ∈ Y := (hYmem z).mpr ⟨hZ hz, hzX⟩
        by_contra hzp
        have : z ∈ Ua := by
          rw [hUadef]
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzp, hzY⟩)
        exact Finset.disjoint_left.mp hZd hz this
    by_cases hp1Z : p1 ∈ Z
    · right
      have hp2Z : p2 ∉ Z := fun h => hZi p2 h (by rw [s_p2]; exact hp1Z)
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        rw [hSdef, Finset.mem_insert]
        rcases Finset.mem_insert.mp (hsub hz) with h | h
        · exact Or.inl h
        · exact Or.inr (Finset.mem_erase.mpr ⟨fun e => hp2Z (e ▸ hz), h⟩)
      · rw [hSk, hZk]
    · left
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        rcases Finset.mem_insert.mp (hsub hz) with h | h
        · exact absurd (h ▸ hz) hp1Z
        · exact h
      · rw [hXk, hZk]
  -- every vertex that meets `D` other than `U_a` has an element of `U ∩ D` that is not blocked
  have hch : ∀ U : SGVert n k, ¬ U.1 ⊆ V.1 ∪ W.1 → U.1 ≠ Ua →
      ∃ x, x ∈ U.1 ∧ x ∉ V.1 ∪ W.1 ∧ (x = z0 → ¬ Disjoint U.1 X) ∧ (x = z1 → ¬ Disjoint U.1 S) := by
    intro U hU hUa
    by_contra hno
    have hbl : ∀ x, x ∈ U.1 → x ∉ V.1 ∪ W.1 → (x = z0 ∧ Disjoint U.1 X) ∨ (x = z1 ∧ Disjoint U.1 S) := by
      intro x hx hx'
      by_contra h
      apply hno
      exact ⟨x, hx, hx', fun e hd' => h (Or.inl ⟨e, hd'⟩), fun e hd' => h (Or.inr ⟨e, hd'⟩)⟩
    have hnU : ∀ y x, y ∈ U.1 → x ∈ U.1 → cycSucc y ≠ x := fun y x hy hx e => U.2.2 y hy (e ▸ hx)
    obtain ⟨x0, hx0U, hx0⟩ := Finset.not_subset.mp hU
    rcases hbl x0 hx0U hx0 with ⟨e0, hdX⟩ | ⟨e1, hdS⟩
    · -- `0 ∈ U` and `U ∩ X = ∅`: then `U = U_a`
      rw [e0] at hx0U
      apply hUa
      have hsub : U.1.erase z0 ⊆ Y.erase p1 := by
        intro y hy
        obtain ⟨hyx, hyU⟩ := Finset.mem_erase.mp hy
        have hyVW : y ∈ V.1 ∪ W.1 := by
          by_contra h
          rcases hbl y hyU h with ⟨e, -⟩ | ⟨e, -⟩
          · exact hyx e
          · rw [e] at hyU
            exact hnU _ _ hx0U hyU s_z0
        refine Finset.mem_erase.mpr ⟨fun e => hnU _ _ (e ▸ hyU) hx0U s_p1, ?_⟩
        exact (hYmem y).mpr ⟨hyVW, fun h => Finset.disjoint_left.mp hdX hyU h⟩
      have heq : U.1.erase z0 = Y.erase p1 := by
        apply Finset.eq_of_subset_of_card_le hsub
        have c1 := Finset.card_erase_of_mem p1Y
        have c2 := Finset.card_erase_of_mem hx0U
        rw [U.2.1] at c2
        omega
      rw [hUadef, ← heq, Finset.insert_erase hx0U]
    · -- `1 ∈ U` and `U ∩ S* = ∅`: impossible
      rw [e1] at hx0U
      exfalso
      have hz0U : z0 ∉ U.1 := fun h => hnU _ _ h hx0U s_z0
      have hq2U : q2 ∉ U.1 := fun h => hnU _ _ hx0U h s_z1
      have hsub : U.1.erase z1 ⊆ insert p2 ((Y.erase p1).erase q2) := by
        intro y hy
        obtain ⟨hyx, hyU⟩ := Finset.mem_erase.mp hy
        have hyVW : y ∈ V.1 ∪ W.1 := by
          by_contra h
          rcases hbl y hyU h with ⟨e, -⟩ | ⟨e, -⟩
          · exact hz0U (e ▸ hyU)
          · exact hyx e
        have hyS : y ∉ S := fun h => Finset.disjoint_left.mp hdS hyU h
        rw [Finset.mem_insert]
        by_cases hyp2 : y = p2
        · exact Or.inl hyp2
        · right
          have hyX : y ∉ X := fun h => hyS (by rw [hSdef]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyp2, h⟩))
          have hyp1 : y ≠ p1 := fun h => hyS (by rw [hSdef, h]; exact Finset.mem_insert_self _ _)
          refine Finset.mem_erase.mpr ⟨fun e => hq2U (e ▸ hyU), Finset.mem_erase.mpr ⟨hyp1, ?_⟩⟩
          exact (hYmem y).mpr ⟨hyVW, hyX⟩
      have hq2' : q2 ∈ Y.erase p1 := Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; omega, q2Y⟩
      have hp2' : p2 ∉ (Y.erase p1).erase q2 := fun h => p2Y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
      have heq : U.1.erase z1 = insert p2 ((Y.erase p1).erase q2) := by
        apply Finset.eq_of_subset_of_card_le hsub
        have c1 := Finset.card_insert_of_notMem hp2'
        have c2 := Finset.card_erase_of_mem hq2'
        have c3 := Finset.card_erase_of_mem p1Y
        have c4 := Finset.card_erase_of_mem hx0U
        rw [U.2.1] at c4
        omega
      have hp2U : p2 ∈ U.1 := Finset.mem_of_mem_erase (heq ▸ Finset.mem_insert_self p2 _)
      have hp3U : p3 ∈ U.1 := by
        have : p3 ∈ insert p2 ((Y.erase p1).erase q2) := by
          refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_erase.mpr ⟨fun h => ?_, p3Y⟩⟩)
          · have := congrArg Fin.val h
            omega
          · have := congrArg Fin.val h
            omega
        rw [← heq] at this
        exact Finset.mem_of_mem_erase this
      exact hnU _ _ hp3U hp2U s_p3
  -- the colouring
  have hz01 : z0 ≠ z1 := fun h => by have := congrArg Fin.val h; omega
  refine colorable_of_assign V W hd (col62 V W X S Ua z0 z1) ?_ ?_
  · intro U x hx
    by_cases h1 : U.1 = X
    · rw [col62_X h1] at hx
      rw [← Option.some_injective _ hx]
      exact z0D
    · by_cases h2 : U.1 = S
      · rw [col62_S h1 h2] at hx
        rw [← Option.some_injective _ hx]
        exact z1D
      · by_cases h3 : U.1 = Ua
        · rw [col62_Ua h1 h2 h3] at hx
          exact absurd hx (Option.some_ne_none x).symm
        · by_cases h4 : U.1 ⊆ V.1 ∪ W.1
          · rw [col62_sp h1 h2 h3 h4] at hx
            exact absurd hx (Option.some_ne_none x).symm
          · obtain ⟨y, -, hy, -, -, hfy⟩ := col62_N h1 h2 h3 h4 (hch U h4 h3)
            rw [hfy] at hx
            rw [← Option.some_injective _ hx]
            exact hy
  · -- the status of a vertex: `X`, `S*`, `U_a`, another special vertex, or a vertex that meets `D`
    have status : ∀ U : SGVert n k,
        (U.1 = X ∧ col62 V W X S Ua z0 z1 U = some z0) ∨
        (U.1 = S ∧ col62 V W X S Ua z0 z1 U = some z1) ∨
        (U.1 = Ua ∧ col62 V W X S Ua z0 z1 U = none) ∨
        (U.1 ≠ X ∧ U.1 ≠ S ∧ U.1 ⊆ V.1 ∪ W.1 ∧ col62 V W X S Ua z0 z1 U = none) ∨
        (∃ x, x ∈ U.1 ∧ x ∉ V.1 ∪ W.1 ∧ (x = z0 → ¬ Disjoint U.1 X) ∧ (x = z1 → ¬ Disjoint U.1 S) ∧
          col62 V W X S Ua z0 z1 U = some x) := by
      intro U
      by_cases h1 : U.1 = X
      · exact Or.inl ⟨h1, col62_X h1⟩
      · by_cases h2 : U.1 = S
        · exact Or.inr (Or.inl ⟨h2, col62_S h1 h2⟩)
        · by_cases h3 : U.1 = Ua
          · exact Or.inr (Or.inr (Or.inl ⟨h3, col62_Ua h1 h2 h3⟩))
          · by_cases h4 : U.1 ⊆ V.1 ∪ W.1
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h4, col62_sp h1 h2 h3 h4⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (col62_N h1 h2 h3 h4 (hch U h4 h3)))))
    intro U U' hUU' hne
    obtain ⟨hUne, hdj⟩ := hUU'
    have hpair : U.1 ⊆ V.1 ∪ W.1 → U'.1 ⊆ V.1 ∪ W.1 →
        (U.1 = V.1 ∧ U'.1 = W.1) ∨ (U.1 = W.1 ∧ U'.1 = V.1) ∨ (U.1 = X ∧ U'.1 = Y) ∨ (U.1 = Y ∧ U'.1 = X) :=
      fun h1 h2 => pair_of_left hd hXY ⟨h1, h2, hdj, U.2.1, U'.2.1, U.2.2, U'.2.2⟩
        (honly U.1 U'.1 ⟨h1, h2, hdj, U.2.1, U'.2.1, U.2.2, U'.2.2⟩)
    have hsame : U.1 = U'.1 → False := fun h => hUne (Subtype.ext h)
    rcases status U with ⟨hX, hc⟩ | ⟨hS, hc⟩ | ⟨hA, hc⟩ | ⟨hX1, hS1, hsp, hc⟩ | ⟨x, hxU, -, hx0, hx1, hc⟩ <;>
      rcases status U' with ⟨hX', hc'⟩ | ⟨hS', hc'⟩ | ⟨hA', hc'⟩ | ⟨hX1', hS1', hsp', hc'⟩ |
        ⟨x', hxU', -, hx0', hx1', hc'⟩ <;> rw [hc, hc']
    · exact absurd (hX.trans hX'.symm) hsame
    · exact fun h => hz01 (Option.some_injective _ h)
    · exact Option.some_ne_none _
    · exact Option.some_ne_none _
    · intro h
      exact hx0' (Option.some_injective _ h).symm (by rw [← hX]; exact hdj.symm)
    · exact fun h => hz01 (Option.some_injective _ h).symm
    · exact absurd (hS.trans hS'.symm) hsame
    · exact Option.some_ne_none _
    · exact Option.some_ne_none _
    · intro h
      exact hx1' (Option.some_injective _ h).symm (by rw [← hS]; exact hdj.symm)
    · exact (Option.some_ne_none _).symm
    · exact (Option.some_ne_none _).symm
    · exact absurd (hA.trans hA'.symm) hsame
    · exfalso
      rcases hdisjUa U'.1 hsp' U'.2.1 U'.2.2 (by rw [← hA]; exact hdj.symm) with h | h
      · exact hX1' h
      · exact hS1' h
    · exact (Option.some_ne_none _).symm
    · exact (Option.some_ne_none _).symm
    · exact (Option.some_ne_none _).symm
    · exfalso
      rcases hdisjUa U.1 hsp U.2.1 U.2.2 (by rw [← hA']; exact hdj) with h | h
      · exact hX1 h
      · exact hS1 h
    · exfalso
      rcases hpair hsp hsp' with h | h | h | h
      · exact hne (sym2_eq_of_special (Or.inl h))
      · exact hne (sym2_eq_of_special (Or.inr h))
      · exact hX1 h.1
      · exact hX1' h.2
    · exact (Option.some_ne_none _).symm
    · intro h
      exact hx0 (Option.some_injective _ h) (by rw [← hX']; exact hdj)
    · intro h
      exact hx1 (Option.some_injective _ h) (by rw [← hS']; exact hdj)
    · exact Option.some_ne_none _
    · exact Option.some_ne_none _
    · intro h
      rw [Option.some_injective _ h] at hxU
      exact Finset.disjoint_left.mp hdj hxU hxU'

/-- Lemma 6.2 for `n = 2k + 4`. -/
theorem lemma62_gen (hn : n = 2 * k + 4) (V W : SGVert n k) (b : ℕ) (hadj : (SG n k).Adj V W)
    (hint : Interlacing V.1 W.1)
    (hD : ∀ x : Fin n, x ∉ V.1 ∪ W.1 ↔ (x.val = 0 ∨ x.val = 1 ∨ x.val = b ∨ x.val = b + 1))
    (hb : 3 ≤ b) (hQ : (b - 2) % 2 = 0) (hP : (n - b - 2) % 2 = 0) (hP4 : 4 ≤ n - b - 2) :
    ((SG n k).deleteEdges {s(V, W)}).Colorable 5 := by
  obtain ⟨p1, hp1⟩ : ∃ x : Fin n, x.val = n - 1 := ⟨⟨n - 1, by omega⟩, rfl⟩
  have p1in : p1 ∈ V.1 ∪ W.1 := by
    have : ¬ (p1 ∉ V.1 ∪ W.1) := fun h => by
      rcases (hD p1).mp h with h | h | h | h <;> omega
    exact Classical.not_not.mp this
  by_cases hV : p1 ∈ V.1
  · -- exchange `V` and `W`
    have hD' : ∀ x : Fin n, x ∉ W.1 ∪ V.1 ↔ (x.val = 0 ∨ x.val = 1 ∨ x.val = b ∨ x.val = b + 1) :=
      fun x => by rw [Finset.union_comm]; exact hD x
    have h := lemma62_W hn W V b hadj.symm ⟨hint.2, hint.1⟩ hD' hb hQ hP hP4
      (fun x hx => by rw [show x = p1 from Fin.ext (hx.trans hp1.symm)]; exact hV)
    rw [Sym2.eq_swap]
    exact h
  · have hW : p1 ∈ W.1 := by
      rcases Finset.mem_union.mp p1in with h | h
      · exact absurd h hV
      · exact h
    exact lemma62_W hn V W b hadj hint hD hb hQ hP hP4
      (fun x hx => by rw [show x = p1 from Fin.ext (hx.trans hp1.symm)]; exact hW)

/-- Lemma 6.2 (with no named input), in the rotated form of `stmt_lemma62`. -/
theorem lemma62 : stmt_lemma62 := fun _ V W b hadj hint hD hb hQ hP hP4 =>
  lemma62_gen rfl V W b hadj hint hD hb hQ hP hP4

end SGCrit
