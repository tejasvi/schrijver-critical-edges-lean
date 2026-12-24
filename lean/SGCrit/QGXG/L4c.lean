import SGCrit.QGXG.L4b

/-!
# Section 9: Lemma 9.7, the cases
-/

namespace SGCrit.QGXG

theorem shift_ge_two {Y : Finset ℕ} (hY : ∀ y ∈ Y, 1 ≤ y) {z : ℕ} (hz : z ∈ shift Y) : 2 ≤ z := by
  obtain ⟨y, hy, rfl⟩ := mem_shift.mp hz
  have := hY y hy
  omega

theorem shift_le {Y : Finset ℕ} {m : ℕ} (hY : ∀ y ∈ Y, y ≤ m) {z : ℕ} (hz : z ∈ shift Y) : z ≤ m + 1 := by
  obtain ⟨y, hy, rfl⟩ := mem_shift.mp hz
  have := hY y hy
  omega

theorem not_mem_shift_card {Y : Finset ℕ} {w k : ℕ} (hY : Y.card + 1 = k) (h : (insert w (shift Y)).card = k) :
    w ∉ shift Y := by
  intro hw
  rw [Finset.insert_eq_of_mem hw, card_shift] at h
  omega

/-- Lemma 9.7 when `a - 2 ∈ Q`, so that `g_a(Q) = (Q + 1) ∪ {1}`. -/
theorem L4_x1 {m k : ℕ} (hk : 2 ≤ k) (hm : 2 * k ≤ m) {P Q : Finset ℕ} (h : AlmostInter m (k - 1) P Q)
    {a b : ℕ} (ha : a = m + 1 ∨ a = m + 2) (hb : b = m + 1 ∨ b = m + 2)
    (hG1 : IsV (m + 2) k (g a Q)) (hG2 : IsV (m + 2) k (g b P)) (hdisj : Disjoint (g a Q) (g b P))
    (hax : a - 2 ∈ Q) : AlmostInter (m + 2) k (g a Q) (g b P) := by
  obtain ⟨hp, L, hcs, halt⟩ := h
  have Hs := l4_setup hk hp hcs halt
  set ℓ := (Q ∪ P).sup id with hℓ_def
  have hG1eq : g a Q = insert 1 (shift Q) := by
    unfold g
    rw [ite_eq_left hax]
  have hbP : b - 2 ∉ P := by
    intro hbP
    have hG2eq : g b P = insert 1 (shift P) := by
      unfold g
      rw [ite_eq_left hbP]
    rw [hG1eq, hG2eq] at hdisj
    exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
  have hG2eq : g b P = insert b (shift P) := by
    unfold g
    rw [ite_eq_right hbP]
  rw [hG1eq] at hG1
  rw [hG2eq] at hG2
  rw [hG1eq, hG2eq] at hdisj ⊢
  have hQr : ∀ z ∈ Q, 1 ≤ z ∧ z ≤ m := hp.2.1.1
  have hPr : ∀ z ∈ P, 1 ≤ z ∧ z ≤ m := hp.1.1
  have h1Q : 1 ∉ shift Q := fun h' => by have := shift_ge_two (fun y hy => (hQr y hy).1) h'; omega
  have h1P : 1 ∉ shift P := fun h' => by have := shift_ge_two (fun y hy => (hPr y hy).1) h'; omega
  have hbP' : b ∉ shift P := not_mem_shift_card (by rw [hp.1.2.1]; omega) hG2.2.1
  have hbQ : b ∉ shift Q := fun h' => Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem h')
    (Finset.mem_insert_self _ _)
  have hb1 : (1 : ℕ) ≠ b := by omega
  have hxS : 1 ∉ shift (Q ∪ P) := by
    rw [shift_union, Finset.mem_union]
    rintro (h' | h')
    · exact h1Q h'
    · exact h1P h'
  have hyS : b ∉ shift (Q ∪ P) := by
    rw [shift_union, Finset.mem_union]
    rintro (h' | h')
    · exact hbQ h'
    · exact hbP' h'
  -- the largest element of `P ∪ Q` lies in `Q`
  have hℓQ : ℓ ∈ Q := by
    rcases ha with rfl | rfl
    · have e : m + 1 - 2 = m - 1 := by omega
      rw [e] at hax
      have hℓge : m - 1 ≤ ℓ := Hs.ℓle _ (Finset.mem_union_left _ hax)
      by_cases hℓeq : ℓ = m - 1
      · rw [hℓeq]
        exact hax
      · have hℓm' : ℓ = m := by
          have := Hs.ℓm
          omega
        rcases Finset.mem_union.mp Hs.ℓS with h' | h'
        · exact h'
        · exfalso
          rw [hℓm'] at h'
          rcases hb with rfl | rfl
          · exact hbP' (succ_mem_shift.mpr h')
          · exact hbP (by rw [show m + 2 - 2 = m by omega]; exact h')
    · have e : m + 2 - 2 = m := by omega
      rw [e] at hax
      have := Hs.ℓle _ (Finset.mem_union_left _ hax)
      have hℓm' : ℓ = m := by
        have := Hs.ℓm
        omega
      rw [hℓm']
      exact hax
  have hcs1 := cs_shift hk hcs.symm Hs.dm (Or.inl rfl) (Or.inr hb) h1Q hbP'
  have hpair : IsPair (m + 2) k (insert 1 (shift Q)) (insert b (shift P)) := ⟨hG1, hG2, hdisj⟩
  refine ⟨hpair, shiftP L, hcs1, (altOK_iff_F hpair hcs1).mpr ?_⟩
  have hS' : insert 1 (shift Q) ∪ insert b (shift P) = insert 1 (insert b (shift (Q ∪ P))) := by
    rw [shift_union]
    ext w
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto
  have hSle : ∀ s ∈ Q ∪ P, s ≤ m := fun s hs => le_trans (Hs.ℓle s hs) Hs.ℓm
  have hS'pos : ∀ s ∈ insert 1 (shift Q) ∪ insert b (shift P), 1 ≤ s := by
    intro s hs
    rw [hS'] at hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact le_refl 1
    · rcases Finset.mem_insert.mp hs with rfl | hs
      · omega
      · have := shift_ge_two Hs.pos hs
        omega
  have hS'le : ∀ s ∈ insert 1 (shift Q) ∪ insert b (shift P), s ≤ b := by
    intro s hs
    rw [hS'] at hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · omega
    · rcases Finset.mem_insert.mp hs with rfl | hs
      · exact le_refl _
      · have := shift_le hSle hs
        omega
  have hcard' := hpair.card_union
  have hindQ : ind Q ℓ = 1 := by simp [ind, hℓQ]
  have hD1 : cD (shiftP L) 1 = 0 := cD_none (fun p hp => by
    obtain ⟨q, hq, rfl⟩ := mem_shiftP.mp hp
    have := Hs.cs.d_mem q hq
    dsimp only
    omega)
  have hC1 : cC (shiftP L) 1 = L.length := by
    rw [← length_shiftP]
    exact cC_all (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := mem_shiftP.mp hp
      dsimp only
      omega)
  have hDb : cD (shiftP L) b = L.length := by
    rw [← length_shiftP]
    exact cD_all (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := mem_shiftP.mp hp
      have := Hs.dm q hq
      dsimp only
      omega)
  have hCb : cC (shiftP L) b = 0 := cC_none (fun p hp => by
    obtain ⟨q, hq, rfl⟩ := mem_shiftP.mp hp
    have := Hs.cs.c_mem q hq
    dsimp only
    omega)
  have hr1 : rk (insert 1 (shift Q) ∪ insert b (shift P)) 1 = 1 :=
    rk_min (Finset.mem_union_left _ (Finset.mem_insert_self _ _)) hS'pos
  have hrb : rk (insert 1 (shift Q) ∪ insert b (shift P)) b = 2 * k := by rw [rk_max hS'le, hcard']
  have hi1 : ind (insert 1 (shift Q)) 1 = 1 := by simp [ind]
  have hib : ind (insert 1 (shift Q)) b = 0 := by
    have : b ∉ insert 1 (shift Q) := by
      rw [Finset.mem_insert]
      rintro (h' | h')
      · exact hb1 h'.symm
      · exact hbQ h'
    simp [ind, this]
  apply F_const_of_points hS' (c0 := (F Q P L ℓ + 1) % 2)
  · intro z hz
    rw [F_shift hb1 (Or.inl rfl) (Or.inr hb) hxS hyS hz (hSle z hz)]
    have e1 : (if (1 : ℕ) = 1 then 1 else 0) = 1 := by simp
    have e2 : (if b = 1 then 1 else 0) = 0 := by simp; omega
    have := Hs.FQP z hz ℓ Hs.ℓS
    omega
  · rw [Hs.Fℓ]
    unfold F
    have := Hs.Fℓ
    omega
  · rw [Hs.Fℓ]
    unfold F
    have := Hs.Fℓ
    omega

/-- Lemma 9.7 when `a - 2 ∉ Q` and `b - 2 ∉ P`, so that `g_a(Q) = (Q + 1) ∪ {a}` and `g_b(P) = (P + 1) ∪ {b}`. -/
theorem L4_noone {m k : ℕ} (hk : 2 ≤ k) (hm : 2 * k ≤ m) {P Q : Finset ℕ} (h : AlmostInter m (k - 1) P Q)
    {a b : ℕ} (ha : a = m + 1 ∨ a = m + 2) (hb : b = m + 1 ∨ b = m + 2)
    (hG1 : IsV (m + 2) k (g a Q)) (hG2 : IsV (m + 2) k (g b P)) (hdisj : Disjoint (g a Q) (g b P))
    (hax : a - 2 ∉ Q) (hby : b - 2 ∉ P) : AlmostInter (m + 2) k (g a Q) (g b P) := by
  obtain ⟨hp, L, hcs, halt⟩ := h
  have Hs := l4_setup hk hp hcs halt
  set ℓ := (Q ∪ P).sup id with hℓ_def
  have hG1eq : g a Q = insert a (shift Q) := by
    unfold g
    rw [ite_eq_right hax]
  have hG2eq : g b P = insert b (shift P) := by
    unfold g
    rw [ite_eq_right hby]
  rw [hG1eq] at hG1
  rw [hG2eq] at hG2
  rw [hG1eq, hG2eq] at hdisj ⊢
  have hQr : ∀ z ∈ Q, 1 ≤ z ∧ z ≤ m := hp.2.1.1
  have hPr : ∀ z ∈ P, 1 ≤ z ∧ z ≤ m := hp.1.1
  have haQ : a ∉ shift Q := not_mem_shift_card (by rw [hp.2.1.2.1]; omega) hG1.2.1
  have hbP : b ∉ shift P := not_mem_shift_card (by rw [hp.1.2.1]; omega) hG2.2.1
  have haG1 : a ∈ insert a (shift Q) := Finset.mem_insert_self _ _
  have hbG2 : b ∈ insert b (shift P) := Finset.mem_insert_self _ _
  have hab : a ≠ b := fun h' => Finset.disjoint_left.mp hdisj haG1 (h' ▸ hbG2)
  have haP : a ∉ shift P := fun h' => Finset.disjoint_left.mp hdisj haG1 (Finset.mem_insert_of_mem h')
  have hbQ : b ∉ shift Q := fun h' => Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem h') hbG2
  have hxS : a ∉ shift (Q ∪ P) := by
    rw [shift_union, Finset.mem_union]
    rintro (h' | h')
    · exact haQ h'
    · exact haP h'
  have hyS : b ∉ shift (Q ∪ P) := by
    rw [shift_union, Finset.mem_union]
    rintro (h' | h')
    · exact hbQ h'
    · exact hbP h'
  have hSle : ∀ s ∈ Q ∪ P, s ≤ m := fun s hs => le_trans (Hs.ℓle s hs) Hs.ℓm
  -- `m ∉ P ∪ Q`, since `m + 1 ∈ {a, b}`
  have hmS : m ∉ Q ∪ P := by
    intro hmS
    have := succ_mem_shift.mpr hmS
    rcases ha with ha' | ha'
    · exact hxS (ha' ▸ this)
    · rcases hb with hb' | hb'
      · exact hyS (hb' ▸ this)
      · exact hab (ha'.trans hb'.symm)
  have hℓm1 : ℓ ≤ m - 1 := by
    have := Hs.ℓm
    have hne : ℓ ≠ m := fun h' => hmS (h' ▸ Hs.ℓS)
    omega
  have hcs1 := cs_shift hk hcs.symm Hs.dm (Or.inr ha) (Or.inr hb) haQ hbP
  have hpair : IsPair (m + 2) k (insert a (shift Q)) (insert b (shift P)) := ⟨hG1, hG2, hdisj⟩
  have hS' : insert a (shift Q) ∪ insert b (shift P) = insert a (insert b (shift (Q ∪ P))) := by
    rw [shift_union]
    ext w
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto
  have hcard' := hpair.card_union
  have hS'le2 : ∀ s ∈ insert a (shift Q) ∪ insert b (shift P), s ≤ m + 2 := by
    intro s hs
    rw [hS'] at hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · omega
    · rcases Finset.mem_insert.mp hs with rfl | hs
      · omega
      · have := shift_le hSle hs
        omega
  have hm2S : m + 2 ∈ insert a (shift Q) ∪ insert b (shift P) := by
    rcases ha with rfl | rfl
    · rcases hb with rfl | rfl
      · omega
      · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  have hr2 : rk (insert a (shift Q) ∪ insert b (shift P)) (m + 2) = 2 * k := by rw [rk_max hS'le2, hcard']
  have hr1 : rk (insert a (shift Q) ∪ insert b (shift P)) (m + 1) + 1 = 2 * k := by
    rw [← rk_erase_of_lt (a := m + 2) (by omega), rk_max, Finset.card_erase_add_one hm2S, hcard']
    intro s hs
    have hsne := (Finset.mem_erase.mp hs).1
    have := hS'le2 s (Finset.mem_of_mem_erase hs)
    omega
  have hDtop : ∀ w, m + 1 ≤ w → cD (shiftP L) w = L.length := fun w hw => by
    rw [← length_shiftP]
    exact cD_all (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := mem_shiftP.mp hp
      have := Hs.dm q hq
      dsimp only
      omega)
  have hCtop : ∀ w, m + 1 ≤ w → cC (shiftP L) w = 0 := fun w hw => cC_none (fun p hp => by
    obtain ⟨q, hq, rfl⟩ := mem_shiftP.mp hp
    have := Hs.cs.c_mem q hq
    dsimp only
    omega)
  have hia : ind (insert a (shift Q)) a = 1 := by simp [ind]
  have hib : ind (insert a (shift Q)) b = 0 := by
    have : b ∉ insert a (shift Q) := by
      rw [Finset.mem_insert]
      rintro (h' | h')
      · exact hab h'.symm
      · exact hbQ h'
    simp [ind, this]
  have hshift : ∀ z ∈ Q ∪ P, F (insert a (shift Q)) (insert b (shift P)) (shiftP L) (z + 1) % 2 =
      F Q P L ℓ % 2 := by
    intro z hz
    rw [F_shift hab (Or.inr ha) (Or.inr hb) hxS hyS hz (hSle z hz)]
    have e1 : (if a = 1 then 1 else 0) = 0 := by simp; omega
    have e2 : (if b = 1 then 1 else 0) = 0 := by simp; omega
    have := Hs.FQP z hz ℓ Hs.ℓS
    omega
  -- is the shifted alternator enough?
  by_cases hgood : (a = m + 1 ∧ ℓ ∈ P) ∨ (a = m + 2 ∧ ℓ ∈ Q)
  · refine ⟨hpair, shiftP L, hcs1, (altOK_iff_F hpair hcs1).mpr ?_⟩
    apply F_const_of_points hS' (c0 := F Q P L ℓ % 2) hshift
    · rcases hgood with ⟨ha', hℓP⟩ | ⟨ha', hℓQ⟩
      · have hiQ : ind Q ℓ = 0 := by
          have : ℓ ∉ Q := fun h' => Finset.disjoint_left.mp Hs.pair.2.2 hℓP h'
          simp [ind, this]
        subst ha'
        have := Hs.Fℓ
        have := hDtop (m + 1) (le_refl _)
        have := hCtop (m + 1) (le_refl _)
        rw [Hs.Fℓ]
        unfold F
        omega
      · have hiQ : ind Q ℓ = 1 := by simp [ind, hℓQ]
        subst ha'
        have := Hs.Fℓ
        have := hDtop (m + 2) (by omega)
        have := hCtop (m + 2) (by omega)
        rw [Hs.Fℓ]
        unfold F
        omega
    · rcases hgood with ⟨ha', hℓP⟩ | ⟨ha', hℓQ⟩
      · have hb' : b = m + 2 := by omega
        have hiQ : ind Q ℓ = 0 := by
          have : ℓ ∉ Q := fun h' => Finset.disjoint_left.mp Hs.pair.2.2 hℓP h'
          simp [ind, this]
        subst hb'
        have := Hs.Fℓ
        have := hDtop (m + 2) (by omega)
        have := hCtop (m + 2) (by omega)
        rw [Hs.Fℓ]
        unfold F
        omega
      · have hb' : b = m + 1 := by omega
        have hiQ : ind Q ℓ = 1 := by simp [ind, hℓQ]
        subst hb'
        have := Hs.Fℓ
        have := hDtop (m + 1) (le_refl _)
        have := hCtop (m + 1) (le_refl _)
        rw [Hs.Fℓ]
        unfold F
        omega
  · -- add the pair `(1, m)`
    push Not at hgood
    -- the largest element is not `m - 1` (independence)
    have hℓm2 : ℓ + 2 ≤ m := by
      by_contra hcon
      have hℓeq : ℓ = m - 1 := by omega
      have hmℓ : ℓ + 1 = m := by omega
      rcases ha with ha' | ha'
      · -- `a = m + 1`, so `ℓ ∈ Q` and `m, m + 1 ∈ G_1`
        have hℓQ : ℓ ∈ Q := by
          rcases Finset.mem_union.mp Hs.ℓS with h' | h'
          · exact h'
          · exact absurd h' (hgood.1 ha')
        have h1 : m ∈ insert a (shift Q) := Finset.mem_insert_of_mem (hmℓ ▸ succ_mem_shift.mpr hℓQ)
        have h2 : m + 1 ∈ insert a (shift Q) := ha' ▸ Finset.mem_insert_self _ _
        exact hG1.2.2.1 m h1 h2
      · -- `a = m + 2`, so `b = m + 1`, `ℓ ∈ P` and `m, m + 1 ∈ G_2`
        have hb' : b = m + 1 := by
          rcases hb with hb' | hb'
          · exact hb'
          · exact absurd (ha'.trans hb'.symm) hab
        have hℓP : ℓ ∈ P := by
          rcases Finset.mem_union.mp Hs.ℓS with h' | h'
          · exact absurd h' (hgood.2 ha')
          · exact h'
        have h1 : m ∈ insert b (shift P) := Finset.mem_insert_of_mem (hmℓ ▸ succ_mem_shift.mpr hℓP)
        have h2 : m + 1 ∈ insert b (shift P) := hb' ▸ Finset.mem_insert_self _ _
        exact hG2.2.2.1 m h1 h2
    have hmQ' : m ∉ shift Q := by
      intro h'
      obtain ⟨z, hz, hzm⟩ := mem_shift.mp h'
      have := Hs.ℓle z (Finset.mem_union_left _ hz)
      omega
    have hmP' : m ∉ shift P := by
      intro h'
      obtain ⟨z, hz, hzm⟩ := mem_shift.mp h'
      have := Hs.ℓle z (Finset.mem_union_right _ hz)
      omega
    have h1Q : 1 ∉ shift Q := fun h' => by have := shift_ge_two (fun y hy => (hQr y hy).1) h'; omega
    have h1P : 1 ∉ shift P := fun h' => by have := shift_ge_two (fun y hy => (hPr y hy).1) h'; omega
    have hA1 : (insert a (shift Q)).filter (fun z => inDC 1 m z) = {a} := by
      ext z
      rw [Finset.mem_filter, Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro ⟨h' | h', hz⟩
        · exact h'
        · exfalso
          have hz' : m ≤ z ∨ z ≤ 1 := hz
          obtain ⟨w, hw, rfl⟩ := mem_shift.mp h'
          have := Hs.ℓle w (Finset.mem_union_left _ hw)
          have := (hQr w hw).1
          omega
      · rintro rfl
        exact ⟨Or.inl rfl, Or.inl (by omega)⟩
    have hB1 : (insert b (shift P)).filter (fun z => inDC 1 m z) = {b} := by
      ext z
      rw [Finset.mem_filter, Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro ⟨h' | h', hz⟩
        · exact h'
        · exfalso
          have hz' : m ≤ z ∨ z ≤ 1 := hz
          obtain ⟨w, hw, rfl⟩ := mem_shift.mp h'
          have := Hs.ℓle w (Finset.mem_union_right _ hw)
          have := (hPr w hw).1
          omega
      · rintro rfl
        exact ⟨Or.inl rfl, Or.inl (by omega)⟩
    have hcs2 : CS (m + 2) k (insert a (shift Q)) (insert b (shift P)) ((1, m) :: shiftP L) := by
      apply hcs1.cons
      · intro p hp
        obtain ⟨q, hq, rfl⟩ := mem_shiftP.mp hp
        have := Hs.cs.c_mem q hq
        dsimp only
        omega
      · intro p hp
        obtain ⟨q, hq, rfl⟩ := mem_shiftP.mp hp
        have := Hs.dm q hq
        dsimp only
        omega
      · omega
      · omega
      · refine ⟨?_, ?_, ?_, ?_⟩
        · rw [Finset.mem_insert]
          rintro (h' | h')
          · omega
          · exact h1Q h'
        · rw [Finset.mem_insert]
          rintro (h' | h')
          · omega
          · exact h1P h'
        · rw [Finset.mem_insert]
          rintro (h' | h')
          · omega
          · exact hmQ' h'
        · rw [Finset.mem_insert]
          rintro (h' | h')
          · omega
          · exact hmP' h'
      · rw [hA1, Finset.card_singleton]
      · rw [hB1, Finset.card_singleton]
    refine ⟨hpair, (1, m) :: shiftP L, hcs2, (altOK_iff_F hpair hcs2).mpr ?_⟩
    apply F_const_of_points hS' (c0 := F Q P L ℓ % 2)
    · intro z hz
      rw [F_cons]
      have := hshift z hz
      have hz1 := Hs.pos z hz
      have hzl := Hs.ℓle z hz
      have e1 : (if m ≤ z + 1 then 1 else 0) = 0 := by simp; omega
      have e2 : (if z + 1 ≤ 1 then 1 else 0) = 0 := by simp; omega
      omega
    · rw [F_cons]
      have e1 : (if m ≤ a then 1 else 0) = 1 := by simp; omega
      have e2 : (if a ≤ 1 then 1 else 0) = 0 := by simp; omega
      rcases ha with ha' | ha'
      · have hℓQ : ℓ ∈ Q := by
          rcases Finset.mem_union.mp Hs.ℓS with h' | h'
          · exact h'
          · exact absurd h' (hgood.1 ha')
        have hiQ : ind Q ℓ = 1 := by simp [ind, hℓQ]
        subst ha'
        have := Hs.Fℓ
        have := hDtop (m + 1) (le_refl _)
        have := hCtop (m + 1) (le_refl _)
        rw [Hs.Fℓ]
        unfold F
        omega
      · have hℓP : ℓ ∈ P := by
          rcases Finset.mem_union.mp Hs.ℓS with h' | h'
          · exact absurd h' (hgood.2 ha')
          · exact h'
        have hiQ : ind Q ℓ = 0 := by
          have : ℓ ∉ Q := fun h' => Finset.disjoint_left.mp Hs.pair.2.2 hℓP h'
          simp [ind, this]
        subst ha'
        have := Hs.Fℓ
        have := hDtop (m + 2) (by omega)
        have := hCtop (m + 2) (by omega)
        rw [Hs.Fℓ]
        unfold F
        omega
    · rw [F_cons]
      have e1 : (if m ≤ b then 1 else 0) = 1 := by simp; omega
      have e2 : (if b ≤ 1 then 1 else 0) = 0 := by simp; omega
      rcases ha with ha' | ha'
      · have hb' : b = m + 2 := by omega
        have hℓQ : ℓ ∈ Q := by
          rcases Finset.mem_union.mp Hs.ℓS with h' | h'
          · exact h'
          · exact absurd h' (hgood.1 ha')
        have hiQ : ind Q ℓ = 1 := by simp [ind, hℓQ]
        subst hb'
        have := Hs.Fℓ
        have := hDtop (m + 2) (by omega)
        have := hCtop (m + 2) (by omega)
        rw [Hs.Fℓ]
        unfold F
        omega
      · have hb' : b = m + 1 := by omega
        have hℓP : ℓ ∈ P := by
          rcases Finset.mem_union.mp Hs.ℓS with h' | h'
          · exact absurd h' (hgood.2 ha')
          · exact h'
        have hiQ : ind Q ℓ = 0 := by
          have : ℓ ∉ Q := fun h' => Finset.disjoint_left.mp Hs.pair.2.2 hℓP h'
          simp [ind, this]
        subst hb'
        have := Hs.Fℓ
        have := hDtop (m + 1) (le_refl _)
        have := hCtop (m + 1) (le_refl _)
        rw [Hs.Fℓ]
        unfold F
        omega

/-- **Lemma 9.7.** Let `n ≥ 2k + 2` (here `n = m + 2`), let `(P, Q)` be an almost-interlacing pair of `(k - 1)`-sets
in `C_{n-2}`, and let `a, b ∈ {n - 1, n}`. If `G_1 = g_a(Q)` and `G_2 = g_b(P)` are disjoint elements of `V(n, k)`,
then `(G_1, G_2)` is almost-interlacing in `C_n`. -/
theorem L4 {m k : ℕ} (hk : 2 ≤ k) (hm : 2 * k ≤ m) {P Q : Finset ℕ} (h : AlmostInter m (k - 1) P Q)
    {a b : ℕ} (ha : a = m + 1 ∨ a = m + 2) (hb : b = m + 1 ∨ b = m + 2)
    (hG1 : IsV (m + 2) k (g a Q)) (hG2 : IsV (m + 2) k (g b P)) (hdisj : Disjoint (g a Q) (g b P)) :
    AlmostInter (m + 2) k (g a Q) (g b P) := by
  by_cases hax : a - 2 ∈ Q
  · exact L4_x1 hk hm h ha hb hG1 hG2 hdisj hax
  · by_cases hby : b - 2 ∈ P
    · exact almostInter_symm (L4_x1 hk hm (almostInter_symm h) hb ha hG2 hG1 hdisj.symm hby)
    · exact L4_noone hk hm h ha hb hG1 hG2 hdisj hax hby

end SGCrit.QGXG
