import SGCrit.Shape.ChainKey

/-!
# Stuck vertices: Case C of Lemma 4.5, the full lemma, and its consequences

Let `U` be stuck (`CEdge.Stuck`). By `all_chain` every element of `U ∩ D` is a chain colour `t + j`, blocked by some chain vertex `S_j`.
`stuck_cases` describes `U`: for some special edge with `q = t + r`, and with `T_j = (V ∪ W) \ S_j`, either `U ∩ D = {t + j}`, `j ≤ r - 2`,
and `U` contains all elements of `T_j` but one, `u ∈ {t - 2j - 1, t - 2j}` (forms (i) and (ii) of the lemma), or
`U ∩ D = {t + j, t + j + 2}`, `j ≤ r - 4`, and `U` contains all elements of `T_j` but `t - 2j - 1` and `t - 2j - 3` (form (iii)).
`lemma45` is Lemma 4.5 with the three forms as in the note. Two consequences of `stuck_cases` finish the proof of Theorem 4.4:

* `col_of_stuck`: a special vertex disjoint from a stuck vertex is a chain vertex, so it has a colour in `D`;
* `stuck_common`: every stuck vertex contains the position `t + 1 - 2r`, so two stuck vertices are not disjoint. -/

namespace SGCrit.Shape

variable {n k : ℕ}

namespace CEdge

variable {E : CEdge n k}

theorem stuck_cases {U : Finset (Fin n)} (hU : E.Stuck U) : 2 ≤ E.r ∧ 2 * E.r ≤ E.t ∧
    ∃ (X Y : Finset (Fin n)) (q : Fin n) (j : ℕ), E.Fl X Y q ∧ q.val = E.t + E.r ∧
      ((j + 2 ≤ E.r ∧ (∀ c, c ∈ U ∧ ¬ E.InVW c ↔ c.val = E.t + j) ∧
          ∃ u : Fin n, u.val < E.t ∧ (u.val + 2 * j + 1 = E.t ∨ 1 ≤ j ∧ u.val + 2 * j = E.t) ∧
            ∀ x, E.InVW x → (x ∈ U ↔ x ∉ E.S Y j ∧ x ≠ u)) ∨
        (j + 4 ≤ E.r ∧ (∀ c, c ∈ U ∧ ¬ E.InVW c ↔ c.val = E.t + j ∨ c.val = E.t + j + 2) ∧
          ∀ x, E.InVW x → (x ∈ U ↔ x ∉ E.S Y j ∧ x.val + 2 * j + 1 ≠ E.t ∧ x.val + 2 * j + 3 ≠ E.t))) := by
  have htn := E.tn
  obtain ⟨c', hc', hcD'⟩ := hU.meet
  have hne : (U.filter (fun x => ¬ E.InVW x)).Nonempty := ⟨c', Finset.mem_filter.mpr ⟨hc', hcD'⟩⟩
  -- the smallest and the largest chain colour in `U`
  obtain ⟨c₀, hc₀, hmin'⟩ := Finset.exists_min_image (U.filter (fun x => ¬ E.InVW x)) (fun x => x.val) hne
  obtain ⟨c₁, hc₁, hmax'⟩ := Finset.exists_max_image (U.filter (fun x => ¬ E.InVW x)) (fun x => x.val) hne
  rw [Finset.mem_filter] at hc₀ hc₁
  have hmin : ∀ c ∈ U, ¬ E.InVW c → c₀.val ≤ c.val := fun c hc hcD => hmin' c (Finset.mem_filter.mpr ⟨hc, hcD⟩)
  have hmax : ∀ c ∈ U, ¬ E.InVW c → c.val ≤ c₁.val := fun c hc hcD => hmax' c (Finset.mem_filter.mpr ⟨hc, hcD⟩)
  obtain ⟨hr, hroom, X, Y, q, j, h, hq, hj, hcj, hS⟩ := all_chain hU hc₀.1 hc₀.2
  obtain ⟨-, -, X₁, Y₁, q₁, i, h₁, hq₁, hi, hci, hS₁⟩ := all_chain hU hc₁.1 hc₁.2
  have hji : j ≤ i := by
    have := hmin c₁ hc₁.1 hc₁.2
    omega
  refine ⟨hr, hroom, X, Y, q, j, h, hq, ?_⟩
  -- `T = (V ∪ W) \ S_j` and `B = T \ U`
  obtain ⟨T, hT⟩ : ∃ T : Finset (Fin n), ∀ x, x ∈ T ↔ E.InVW x ∧ x ∉ E.S Y j :=
    ⟨Finset.univ.filter (fun x => E.InVW x ∧ x ∉ E.S Y j), fun x => by
      rw [Finset.mem_filter]
      exact ⟨fun h1 => h1.2, fun h1 => ⟨Finset.mem_univ x, h1⟩⟩⟩
  have hTk : T.card = k := by
    have e : T = (E.V ∪ E.W) \ E.S Y j := by
      ext x
      rw [hT, Finset.mem_sdiff, Finset.mem_union]
    have hsub : E.S Y j ⊆ E.V ∪ E.W := fun x hx => Finset.mem_union.mpr (S_sub h hx)
    rw [e, Finset.card_sdiff_of_subset hsub, card_S h j (by omega), Finset.card_union_of_disjoint (Finset.disjoint_left.mpr E.dis),
      E.cardV, E.cardW]
    omega
  have hBA := card_sdiff_eq (E := E) hU.card hTk (fun x hx => ((hT x).mp hx).1)
    (fun x hx hxT => (hT x).mpr ⟨hxT, fun h1 => hS x h1 hx⟩)
  have memB : ∀ x, E.InVW x → x ∉ E.S Y j → x ∉ U → x ∈ T \ U := fun x h1 h2 h3 =>
    Finset.mem_sdiff.mpr ⟨(hT x).mpr ⟨h1, h2⟩, h3⟩
  -- the positions `t - 2m - 1` with `j ≤ m < i` lie in `T \ U`
  have hp : ∀ m, j ≤ m → m < i → ∀ p : Fin n, p.val + 2 * m + 1 = E.t → p ∈ T \ U := by
    intro m h1 h2 p h3
    have hpV : p ∈ E.V := (E.pV p (by omega)).mpr (by omega)
    refine memB p (Or.inl hpV) (fun h4 => ?_) (hS₁ p (mem_S.mpr (Or.inr (Or.inl ⟨by omega, by omega, hpV⟩))))
    have := (mem_S_lt (by omega)).mp h4
    omega
  have hle1 : i - j ≤ (T \ U).card := by
    have hsub : (Finset.Ico j i).image (fun m => E.t - 2 * m - 1) ⊆ (T \ U).image (fun x => x.val) := by
      intro m hm
      obtain ⟨m', hm', rfl⟩ := Finset.mem_image.mp hm
      rw [Finset.mem_Ico] at hm'
      exact Finset.mem_image.mpr ⟨⟨E.t - 2 * m' - 1, by omega⟩,
        hp m' hm'.1 hm'.2 _ (by show E.t - 2 * m' - 1 + 2 * m' + 1 = E.t; omega), rfl⟩
    have hinj : Set.InjOn (fun m => E.t - 2 * m - 1) (Finset.Ico j i : Finset ℕ) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_Ico] at ha hb
      have hab' : E.t - 2 * a - 1 = E.t - 2 * b - 1 := hab
      omega
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ico] at h1
    exact h1.trans Finset.card_image_le
  -- the chain colours in `U` are not consecutive
  have hle2 : (U.filter (fun x => ¬ E.InVW x)).card ≤ (i - j) / 2 + 1 := by
    have h1 : (U.filter (fun x => ¬ E.InVW x)).card ≤ (Finset.range ((i - j) / 2 + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun x => (x.val - c₀.val) / 2) ?_ ?_
      · intro x hx
        rw [Finset.mem_coe, Finset.mem_filter] at hx
        have h2 := hmin x hx.1 hx.2
        have h3 := hmax x hx.1 hx.2
        show (x.val - c₀.val) / 2 ∈ ((Finset.range ((i - j) / 2 + 1) : Finset ℕ) : Set ℕ)
        rw [Finset.mem_coe, Finset.mem_range]
        omega
      · intro x hx y hy hxy
        rw [Finset.mem_coe, Finset.mem_filter] at hx hy
        have hxy' : (x.val - c₀.val) / 2 = (y.val - c₀.val) / 2 := hxy
        have h2 := hmin x hx.1 hx.2
        have h3 := hmin y hy.1 hy.2
        have h4 : ¬ x.val + 1 = y.val := fun h5 => not_mem_succ hU.ind h5 hx.1 hy.1
        have h5 : ¬ y.val + 1 = x.val := fun h6 => not_mem_succ hU.ind h6 hy.1 hx.1
        apply Fin.ext
        omega
    rwa [Finset.card_range] at h1
  have hne1 : i ≠ j + 1 := fun h1 => not_mem_succ hU.ind (show c₀.val + 1 = c₁.val by omega) hc₀.1 hc₁.1
  -- the position `t + r` lies in `T`
  have hqT : E.InVW q ∧ q ∉ E.S Y j := by
    refine ⟨h.mem, fun h1 => ?_⟩
    rw [mem_S_ge (by omega)] at h1
    exact ((h.compl q).mp h1).2 (h.at_q.mpr (E.next q hq))
  have hij : i = j ∨ i = j + 2 := by omega
  rcases hij with hij | hij
  · -- one chain colour: `T \ U` has one element
    have hB1 : (T \ U).card ≤ 1 := by
      rw [hBA]
      refine hle2.trans ?_
      omega
    have huniq := Finset.card_le_one.mp hB1
    obtain ⟨p, hp1⟩ : ∃ p : Fin n, p.val + 2 * j + 1 = E.t :=
      ⟨⟨E.t - 2 * j - 1, by omega⟩, by show E.t - 2 * j - 1 + 2 * j + 1 = E.t; omega⟩
    have hpT : E.InVW p ∧ p ∉ E.S Y j := by
      refine ⟨E.lt_T (by omega), fun h4 => ?_⟩
      have := (mem_S_lt (by omega)).mp h4
      omega
    obtain ⟨u, huB, hut, hu⟩ : ∃ u ∈ T \ U, u.val < E.t ∧ (u.val + 2 * j + 1 = E.t ∨ 1 ≤ j ∧ u.val + 2 * j = E.t) := by
      rcases Nat.eq_zero_or_pos j with hj0 | hj0
      · exact ⟨p, memB p hpT.1 hpT.2 (fun h4 => not_mem_succ hU.ind (show p.val + 1 = c₀.val by omega) h4 hc₀.1), by omega, Or.inl hp1⟩
      · by_cases hpU : p ∈ U
        · obtain ⟨p', hp'⟩ : ∃ p' : Fin n, p'.val + 2 * j = E.t :=
            ⟨⟨E.t - 2 * j, by omega⟩, by show E.t - 2 * j + 2 * j = E.t; omega⟩
          refine ⟨p', memB p' (E.lt_T (by omega)) (fun h4 => ?_) (not_mem_succ hU.ind (show p.val + 1 = p'.val by omega) hpU), by omega,
            Or.inr ⟨hj0, hp'⟩⟩
          have := (mem_S_lt (by omega)).mp h4
          omega
        · exact ⟨p, memB p hpT.1 hpT.2 hpU, by omega, Or.inl hp1⟩
    refine Or.inl ⟨?_, fun c => ⟨fun hc => ?_, fun hc => ?_⟩, u, hut, hu, fun x hxT => ⟨fun hxU => ⟨fun h1 => hS x h1 hxU, ?_⟩, ?_⟩⟩
    · by_contra hcon
      have h1 := huniq q (memB q hqT.1 hqT.2 (not_mem_succ hU.ind (show c₀.val + 1 = q.val by omega) hc₀.1)) u huB
      rw [← h1] at hut
      omega
    · have h1 := hmin c hc.1 hc.2
      have h2 := hmax c hc.1 hc.2
      omega
    · rw [show c = c₀ from Fin.ext (by omega)]
      exact hc₀
    · rintro rfl
      exact (Finset.mem_sdiff.mp huB).2 hxU
    · rintro ⟨hxS, hxu⟩
      by_contra hxU
      exact hxu (huniq x (memB x hxT hxS hxU) u huB)
  · -- two chain colours: `T \ U` has two elements
    have hB2 : (T \ U).card ≤ 2 := by
      rw [hBA]
      refine hle2.trans ?_
      omega
    obtain ⟨p, hp1⟩ : ∃ p : Fin n, p.val + 2 * j + 1 = E.t :=
      ⟨⟨E.t - 2 * j - 1, by omega⟩, by show E.t - 2 * j - 1 + 2 * j + 1 = E.t; omega⟩
    obtain ⟨p', hp3⟩ : ∃ p' : Fin n, p'.val + 2 * j + 3 = E.t :=
      ⟨⟨E.t - 2 * j - 3, by omega⟩, by show E.t - 2 * j - 3 + 2 * j + 3 = E.t; omega⟩
    have hpB := hp j le_rfl (by omega) p hp1
    have hpB' := hp (j + 1) (by omega) (by omega) p' (by omega)
    have hpp : p ≠ p' := fun h1 => by
      rw [h1] at hp1
      omega
    have htwo : ∀ x ∈ T \ U, x = p ∨ x = p' := by
      intro x hx
      by_contra hcon
      have h1 : x ≠ p := fun h2 => hcon (Or.inl h2)
      have h2 : x ≠ p' := fun h3 => hcon (Or.inr h3)
      have h3 := Finset.two_lt_card.mpr ⟨x, hx, p, hpB, p', hpB', h1, h2, hpp⟩
      omega
    refine Or.inr ⟨?_, fun c => ⟨fun hc => ?_, fun hc => ?_⟩,
      fun x hxT => ⟨fun hxU => ⟨fun h1 => hS x h1 hxU, fun h1 => ?_, fun h1 => ?_⟩, ?_⟩⟩
    · by_contra hcon
      rcases htwo q (memB q hqT.1 hqT.2 (not_mem_succ hU.ind (show c₁.val + 1 = q.val by omega) hc₁.1)) with h1 | h1
      · rw [h1] at hq
        omega
      · rw [h1] at hq
        omega
    · have h1 := hmin c hc.1 hc.2
      have h2 := hmax c hc.1 hc.2
      have h3 : ¬ c₀.val + 1 = c.val := fun h4 => not_mem_succ hU.ind h4 hc₀.1 hc.1
      omega
    · rcases hc with hc | hc
      · rw [show c = c₀ from Fin.ext (by omega)]
        exact hc₀
      · rw [show c = c₁ from Fin.ext (by omega)]
        exact hc₁
    · rw [show x = p from Fin.ext (by omega)] at hxU
      exact (Finset.mem_sdiff.mp hpB).2 hxU
    · rw [show x = p' from Fin.ext (by omega)] at hxU
      exact (Finset.mem_sdiff.mp hpB').2 hxU
    · rintro ⟨hxS, h1, h2⟩
      by_contra hxU
      rcases htwo x (memB x hxT hxS hxU) with h3 | h3
      · rw [h3] at h1
        exact h1 hp1
      · rw [h3] at h2
        exact h2 hp3

/-- **Lemma 4.5 of the note** for an edge in normal form: if `U` is stuck, then `r ≥ 2`, and for some special edge `{X, Y}` with `q = t + r`
one of the following holds, where `T_j = (V ∪ W) \ S_j`:
(i) `U ∩ D = {t}` and `U \ D = X \ {t - 1}`;
(ii) `U ∩ D = {t + j}` with `1 ≤ j ≤ r - 2`, and `U \ D = T_j \ {u}` with `u ∈ {t - 2j - 1, t - 2j}`;
(iii) `U ∩ D = {t + j, t + j + 2}` with `j ≤ r - 4`, and `U \ D = T_j ∩ T_{j+2}`. -/
theorem lemma45 {U : Finset (Fin n)} (hU : E.Stuck U) : 2 ≤ E.r ∧
    ∃ (X Y : Finset (Fin n)) (q : Fin n), E.Fl X Y q ∧ q.val = E.t + E.r ∧
      (((∀ c, c ∈ U ∧ ¬ E.InVW c ↔ c.val = E.t) ∧ ∀ x, E.InVW x → (x ∈ U ↔ x ∈ X ∧ x.val + 1 ≠ E.t)) ∨
        (∃ j, 1 ≤ j ∧ j + 2 ≤ E.r ∧ (∀ c, c ∈ U ∧ ¬ E.InVW c ↔ c.val = E.t + j) ∧
          ∃ u : Fin n, (u.val + 2 * j + 1 = E.t ∨ u.val + 2 * j = E.t) ∧ ∀ x, E.InVW x → (x ∈ U ↔ x ∉ E.S Y j ∧ x ≠ u)) ∨
        ∃ j, j + 4 ≤ E.r ∧ (∀ c, c ∈ U ∧ ¬ E.InVW c ↔ c.val = E.t + j ∨ c.val = E.t + j + 2) ∧
          ∀ x, E.InVW x → (x ∈ U ↔ x ∉ E.S Y j ∧ x ∉ E.S Y (j + 2))) := by
  obtain ⟨hr, hroom, X, Y, q, j, h, hq, hcase⟩ := stuck_cases hU
  refine ⟨hr, X, Y, q, h, hq, ?_⟩
  rcases hcase with ⟨hj, hD, u, hut, hu, hall⟩ | ⟨hj, hD, hall⟩
  · rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0
      refine Or.inl ⟨hD, fun x hx => ?_⟩
      have e : x ≠ u ↔ x.val + 1 ≠ E.t := by
        rw [Ne, Fin.ext_iff]
        omega
      rw [hall x hx, S_zero h, flip_X_iff h, e]
      exact ⟨fun h1 => ⟨⟨hx, h1.1⟩, h1.2⟩, fun h1 => ⟨h1.1.2, h1.2⟩⟩
    · exact Or.inr (Or.inl ⟨j, hj0, hj, hD, u, hu.imp id fun h1 => h1.2, hall⟩)
  · refine Or.inr (Or.inr ⟨j, hj, hD, fun x hx => ?_⟩)
    rw [hall x hx]
    by_cases hxt : x.val < E.t
    · rw [mem_S_lt hxt, mem_S_lt hxt]
      omega
    · rw [mem_S_ge (by omega), mem_S_ge (by omega)]
      exact ⟨fun h1 => ⟨h1.1, h1.1⟩, fun h1 => ⟨h1.1, by omega, by omega⟩⟩

/-- A special vertex disjoint from a stuck vertex is a chain vertex; so it has a colour in `D`. -/
theorem col_of_stuck {U Z : Finset (Fin n)} (hU : E.Stuck U) (hZs : ∀ x ∈ Z, E.InVW x) (hZk : Z.card = k) (hZi : CycIndep Z)
    (hZU : ∀ x ∈ Z, x ∉ U) : ∃ c, E.Col Z c := by
  have htr := E.tr
  obtain ⟨hr, hroom, X, Y, q, j, h, hq, hcase⟩ := stuck_cases hU
  have fin : ∀ i, i < E.r → (∀ x ∈ Z, x ∈ E.S Y i) → ∃ c, E.Col Z c := by
    intro i hi hsub
    have e : Z = E.S Y i := Finset.eq_of_subset_of_card_le hsub (by rw [card_S h i (by omega), hZk])
    rw [e]
    exact ⟨⟨E.t + i, by omega⟩, Col.C h hq hr hi rfl⟩
  rcases hcase with ⟨hj, -, u, hut, hu, hall⟩ | ⟨hj, -, hall⟩
  · have hz : ∀ x ∈ Z, x ∈ E.S Y j ∨ x = u := by
      intro x hx
      by_contra hcon
      exact hZU x hx ((hall x (hZs x hx)).mpr ⟨fun h1 => hcon (Or.inl h1), fun h1 => hcon (Or.inr h1)⟩)
    by_cases huZ : u ∈ Z
    · have hge : ∀ i, ∀ x ∈ Z, E.t ≤ x.val → x ∈ E.S Y i := by
        intro i x hx hxt
        rcases hz x hx with h1 | h1
        · rw [mem_S_ge hxt] at h1 ⊢
          exact h1
        · rw [h1] at hxt
          omega
      rcases hu with hu | ⟨hj1, hu⟩
      · refine fin (j + 1) (by omega) (fun x hx => ?_)
        by_cases hxt : x.val < E.t
        · have hxw : ¬ x.val + 1 = u.val := fun h1 => not_mem_succ hZi h1 hx huZ
          rw [mem_S_lt hxt]
          rcases hz x hx with h1 | h1
          · rw [mem_S_lt hxt] at h1
            omega
          · rw [h1]
            omega
        · exact hge _ x hx (by omega)
      · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        refine fin i (by omega) (fun x hx => ?_)
        by_cases hxt : x.val < E.t
        · have hxw : ¬ u.val + 1 = x.val := fun h1 => not_mem_succ hZi h1 huZ hx
          rw [mem_S_lt hxt]
          rcases hz x hx with h1 | h1
          · rw [mem_S_lt hxt] at h1
            omega
          · rw [h1]
            omega
        · exact hge _ x hx (by omega)
    · exact fin j (by omega) (fun x hx => (hz x hx).resolve_right (fun h1 => huZ (h1 ▸ hx)))
  · have hz : ∀ x ∈ Z, x ∈ E.S Y j ∨ x.val + 2 * j + 1 = E.t ∨ x.val + 2 * j + 3 = E.t := by
      intro x hx
      by_contra hcon
      exact hZU x hx ((hall x (hZs x hx)).mpr ⟨fun h1 => hcon (Or.inl h1), fun h1 => hcon (Or.inr (Or.inl h1)),
        fun h1 => hcon (Or.inr (Or.inr h1))⟩)
    have hge : ∀ i, ∀ x ∈ Z, E.t ≤ x.val → x ∈ E.S Y i := by
      intro i x hx hxt
      rcases hz x hx with h1 | h1 | h1
      · rw [mem_S_ge hxt] at h1 ⊢
        exact h1
      · omega
      · omega
    by_cases h3 : ∃ p ∈ Z, p.val + 2 * j + 3 = E.t
    · obtain ⟨p, hpZ, hp⟩ := h3
      refine fin (j + 2) (by omega) (fun x hx => ?_)
      by_cases hxt : x.val < E.t
      · have hx1 : ¬ x.val + 1 = p.val := fun h1 => not_mem_succ hZi h1 hx hpZ
        have hx2 : ¬ p.val + 1 = x.val := fun h1 => not_mem_succ hZi h1 hpZ hx
        rw [mem_S_lt hxt]
        rcases hz x hx with h1 | h1 | h1
        · rw [mem_S_lt hxt] at h1
          omega
        · omega
        · omega
      · exact hge _ x hx (by omega)
    · by_cases h1 : ∃ p ∈ Z, p.val + 2 * j + 1 = E.t
      · obtain ⟨p, hpZ, hp⟩ := h1
        refine fin (j + 1) (by omega) (fun x hx => ?_)
        by_cases hxt : x.val < E.t
        · have hx1 : ¬ x.val + 1 = p.val := fun h1 => not_mem_succ hZi h1 hx hpZ
          rw [mem_S_lt hxt]
          rcases hz x hx with h1 | h1 | h1
          · rw [mem_S_lt hxt] at h1
            omega
          · omega
          · exact absurd ⟨x, hx, h1⟩ h3
        · exact hge _ x hx (by omega)
      · refine fin j (by omega) (fun x hx => ?_)
        rcases hz x hx with h2 | h2 | h2
        · exact h2
        · exact absurd ⟨x, hx, h2⟩ h1
        · exact absurd ⟨x, hx, h2⟩ h3

/-- Every stuck vertex contains the position `t + 1 - 2r`. -/
theorem stuck_common {U : Finset (Fin n)} (hU : E.Stuck U) {v : Fin n} (hv : v.val + 2 * E.r = E.t + 1) : v ∈ U := by
  obtain ⟨hr, hroom, X, Y, q, j, h, hq, hcase⟩ := stuck_cases hU
  have hvS : j < E.r → v ∉ E.S Y j := fun hj h1 => by
    have := (mem_S_lt (by omega)).mp h1
    omega
  rcases hcase with ⟨hj, -, u, hut, hu, hall⟩ | ⟨hj, -, hall⟩
  · refine (hall v (E.lt_T (by omega))).mpr ⟨hvS (by omega), fun h1 => ?_⟩
    rw [← h1] at hu
    omega
  · exact (hall v (E.lt_T (by omega))).mpr ⟨hvS (by omega), by omega, by omega⟩

end CEdge

end SGCrit.Shape
