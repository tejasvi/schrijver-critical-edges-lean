import SGCrit.QGXG.Move

/-!
# Section 9: Lemma 9.4, the cases without an element of `B` above `max C`

Let `(C, B)` be a pair in `C_m` with an alternator `P` (seen in `C_{m+1}` by Lemma 9.3, so all `d_i ≤ m`), and let
`C' = cl(C, m + 1)`. If `1 ∈ C`, then `C' = (C ∖ {1}) ∪ {m + 1}` (`L2_case1`); if `1 ∉ C` and no element of `B` lies
above `c* = max C`, then `C' = (C ∖ {c*}) ∪ {m + 1}` (`L2_case2`). In both cases `P` is an alternator of `(C', B)`.
-/

namespace SGCrit.QGXG

theorem L2_case1 {m k : ℕ} {C B : Finset ℕ} {P : List (ℕ × ℕ)} (hk : 2 ≤ k) (hm : 2 * k + 1 ≤ m)
    (hp : IsPair m k C B) (hcs : CS (m + 1) k C B P) (hd : ∀ p ∈ P, p.2 ≤ m)
    (hF : ∀ x ∈ C ∪ B, ∀ y ∈ C ∪ B, F C B P x % 2 = F C B P y % 2) (h1 : 1 ∈ C) :
    AlmostInter (m + 1) k (insert (m + 1) (C.erase 1)) B := by
  obtain ⟨⟨hCr, hCk, hCs, hCw⟩, hBV, hdisj⟩ := hp
  have hCm : ∀ x ∈ C, x ≤ m := fun x hx => (hCr x hx).2
  have hBm : ∀ x ∈ B, x ≤ m := fun x hx => (hBV.1 x hx).2
  have hmC : m + 1 ∉ C := fun h => by have := hCm _ h; omega
  have h1B : 1 ∉ B := Finset.disjoint_left.mp hdisj h1
  have hmC1 : m ∉ C := fun h => hCw ⟨h, h1⟩
  have hV : IsV (m + 1) k (insert (m + 1) (C.erase 1)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · omega
      · have := hCr x (Finset.mem_of_mem_erase hx)
        omega
    · rw [Finset.card_insert_of_notMem (fun h => hmC (Finset.mem_of_mem_erase h)), Finset.card_erase_of_mem h1,
        hCk]
      omega
    · intro x hx hx1
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rcases Finset.mem_insert.mp hx1 with h | h
        · omega
        · have := hCm _ (Finset.mem_of_mem_erase h)
          omega
      · have hxC := Finset.mem_of_mem_erase hx
        rcases Finset.mem_insert.mp hx1 with h | h
        · have hx' : x = m := by omega
          exact hmC1 (hx' ▸ hxC)
        · exact hCs x hxC (Finset.mem_of_mem_erase h)
    · rintro ⟨-, h⟩
      rcases Finset.mem_insert.mp h with h | h
      · omega
      · exact (Finset.mem_erase.mp h).1 rfl
  have hpair : IsPair (m + 1) k (insert (m + 1) (C.erase 1)) B := by
    refine ⟨hV, hBV.succ, ?_⟩
    rw [Finset.disjoint_insert_left]
    exact ⟨fun h => by have := hBm _ h; omega, Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hdisj⟩
  have hcs' := cs_move hcs h1 (fun p hp => Or.inr (hcs.c_mem p hp).1) hd (by omega) hCm
  refine ⟨hpair, P, hcs', (altOK_iff_F hpair hcs').mpr ?_⟩
  have hS := union_move (C := C) (B := B) (m := m + 1) h1B
  have hcard : (insert (m + 1) (C.erase 1) ∪ B).card = 2 * k := hpair.card_union
  have hD1 : cD P (m + 1) = P.length := cD_all (fun p hp => by have := hcs.d_mem p hp; omega)
  have hC1 : cC P (m + 1) = 0 := cC_none (fun p hp => by have := hcs.c_mem p hp; omega)
  have hD2 : cD P 1 = 0 := cD_none (fun p hp => by have := hcs.d_mem p hp; omega)
  have hC2 : cC P 1 = P.length := cC_all (fun p hp => (hcs.c_mem p hp).1)
  have hpos : ∀ s ∈ C ∪ B, 1 ≤ s := by
    intro s hs
    rcases Finset.mem_union.mp hs with h | h
    · exact (hCr s h).1
    · exact (hBV.1 s h).1
  have hr1 : rk (C ∪ B) 1 = 1 := rk_min (Finset.mem_union_left _ h1) hpos
  have hr2 : rk (insert (m + 1) (C.erase 1) ∪ B) (m + 1) = 2 * k := by
    rw [rk_max, hcard]
    intro s hs
    rw [hS] at hs
    rcases Finset.mem_insert.mp hs with h | h
    · omega
    · rcases Finset.mem_union.mp (Finset.mem_of_mem_erase h) with h' | h'
      · have := hCm s h'
        omega
      · have := hBm s h'
        omega
  apply const_transfer (swapTo (m + 1) 1) 1 _ _ hF
  · intro x hx
    by_cases hxm : x = m + 1
    · rw [hxm, swapTo_eq]
      exact Finset.mem_union_left _ h1
    · rw [swapTo_ne hxm]
      rw [hS] at hx
      rcases Finset.mem_insert.mp hx with h | h
      · exact absurd h hxm
      · exact Finset.mem_of_mem_erase h
  · intro x hx
    by_cases hxm : x = m + 1
    · rw [hxm, swapTo_eq]
      have e1 : ind (insert (m + 1) (C.erase 1)) (m + 1) = 1 := ind_move_top
      have e2 : ind C 1 = 1 := by simp [ind, h1]
      unfold F
      omega
    · rw [swapTo_ne hxm]
      rw [hS] at hx
      rcases Finset.mem_insert.mp hx with h | h
      · exact absurd h hxm
      · have hx1 : x ≠ 1 := (Finset.mem_erase.mp h).1
        have hxS : x ∈ C ∪ B := Finset.mem_of_mem_erase h
        have hxle : x ≤ m := by
          rcases Finset.mem_union.mp hxS with h' | h'
          · exact hCm x h'
          · exact hBm x h'
        have hrk : rk (insert (m + 1) (C.erase 1) ∪ B) x + 1 = rk (C ∪ B) x := by
          rw [hS, rk_insert_of_lt (by omega)]
          exact rk_erase_of_le (Finset.mem_union_left _ h1) (hpos x hxS)
        have e1 := ind_move (C := C) hxm hx1
        unfold F
        omega

theorem L2_case2 {m k : ℕ} {C B : Finset ℕ} {P : List (ℕ × ℕ)} (hk : 2 ≤ k) (hm : 2 * k + 1 ≤ m)
    (hp : IsPair m k C B) (hcs : CS (m + 1) k C B P) (hd : ∀ p ∈ P, p.2 ≤ m)
    (hF : ∀ x ∈ C ∪ B, ∀ y ∈ C ∪ B, F C B P x % 2 = F C B P y % 2) (h1 : 1 ∉ C)
    (hB : ∀ b ∈ B, b ≤ C.sup id) :
    AlmostInter (m + 1) k (insert (m + 1) (C.erase (C.sup id))) B := by
  have hpS := hp
  have hpS' : IsPair (m + 1) k C B := ⟨hp.1.succ, hp.2.1.succ, hp.2.2⟩
  obtain ⟨⟨hCr, hCk, hCs, hCw⟩, hBV, hdisj⟩ := hp
  set c := C.sup id with hc_def
  have hCm : ∀ x ∈ C, x ≤ m := fun x hx => (hCr x hx).2
  have hBm : ∀ x ∈ B, x ≤ m := fun x hx => (hBV.1 x hx).2
  have hmC : m + 1 ∉ C := fun h => by have := hCm _ h; omega
  have hne : C.Nonempty := by
    rw [← Finset.card_pos, hCk]
    omega
  obtain ⟨c0, hc0, hc0e⟩ := Finset.exists_mem_eq_sup C hne id
  have hcC : c ∈ C := by
    rw [hc_def, hc0e]
    exact hc0
  have hle : ∀ x ∈ C, x ≤ c := fun x hx => Finset.le_sup (f := id) hx
  have hcB : c ∉ B := Finset.disjoint_left.mp hdisj hcC
  have hcm : c ≤ m := hCm c hcC
  -- every `d_i` lies below `c` (Lemma 9.2)
  have hdc : ∀ p ∈ P, p.2 < c := by
    intro p hp
    obtain ⟨a, haC, hda⟩ := (profile hpS' hcs hp).1
    have h1 := hle a haC
    have h2 := (hcs.notin p hp).2.2.1
    have h3 : p.2 ≠ c := fun h => h2 (h ▸ hcC)
    omega
  have hV : IsV (m + 1) k (insert (m + 1) (C.erase c)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · omega
      · have := hCr x (Finset.mem_of_mem_erase hx)
        omega
    · rw [Finset.card_insert_of_notMem (fun h => hmC (Finset.mem_of_mem_erase h)), Finset.card_erase_of_mem hcC,
        hCk]
      omega
    · intro x hx hx1
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rcases Finset.mem_insert.mp hx1 with h | h
        · omega
        · have := hCm _ (Finset.mem_of_mem_erase h)
          omega
      · have hxC := Finset.mem_of_mem_erase hx
        have hxc := (Finset.mem_erase.mp hx).1
        rcases Finset.mem_insert.mp hx1 with h | h
        · have h' := hle x hxC
          omega
        · exact hCs x hxC (Finset.mem_of_mem_erase h)
    · rintro ⟨-, h⟩
      rcases Finset.mem_insert.mp h with h | h
      · omega
      · exact h1 (Finset.mem_of_mem_erase h)
  have hpair : IsPair (m + 1) k (insert (m + 1) (C.erase c)) B := by
    refine ⟨hV, hBV.succ, ?_⟩
    rw [Finset.disjoint_insert_left]
    exact ⟨fun h => by have := hBm _ h; omega, Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hdisj⟩
  have hcs' := cs_move hcs hcC (fun p hp => Or.inl (le_of_lt (hdc p hp))) hd (by omega) hCm
  refine ⟨hpair, P, hcs', (altOK_iff_F hpair hcs').mpr ?_⟩
  have hS := union_move (C := C) (B := B) (m := m + 1) hcB
  have hcard : (insert (m + 1) (C.erase c) ∪ B).card = 2 * k := hpair.card_union
  have hD1 : cD P (m + 1) = P.length := cD_all (fun p hp => by have := hcs.d_mem p hp; omega)
  have hC1 : cC P (m + 1) = 0 := cC_none (fun p hp => by have := hcs.c_mem p hp; omega)
  have hD2 : cD P c = P.length := cD_all (fun p hp => le_of_lt (hdc p hp))
  have hC2 : cC P c = 0 := cC_none (fun p hp => lt_trans (hcs.lt p hp) (hdc p hp))
  have hSle : ∀ s ∈ C ∪ B, s ≤ c := by
    intro s hs
    rcases Finset.mem_union.mp hs with h | h
    · exact hle s h
    · exact hB s h
  have hr1 : rk (C ∪ B) c = 2 * k := by
    rw [rk_max hSle, hpS.card_union]
  have hr2 : rk (insert (m + 1) (C.erase c) ∪ B) (m + 1) = 2 * k := by
    rw [rk_max, hcard]
    intro s hs
    rw [hS] at hs
    rcases Finset.mem_insert.mp hs with h | h
    · omega
    · have := hSle s (Finset.mem_of_mem_erase h)
      omega
  apply const_transfer (swapTo (m + 1) c) 0 _ _ hF
  · intro x hx
    by_cases hxm : x = m + 1
    · rw [hxm, swapTo_eq]
      exact Finset.mem_union_left _ hcC
    · rw [swapTo_ne hxm]
      rw [hS] at hx
      rcases Finset.mem_insert.mp hx with h | h
      · exact absurd h hxm
      · exact Finset.mem_of_mem_erase h
  · intro x hx
    by_cases hxm : x = m + 1
    · rw [hxm, swapTo_eq]
      have e1 : ind (insert (m + 1) (C.erase c)) (m + 1) = 1 := ind_move_top
      have e2 : ind C c = 1 := by simp [ind, hcC]
      unfold F
      omega
    · rw [swapTo_ne hxm]
      rw [hS] at hx
      rcases Finset.mem_insert.mp hx with h | h
      · exact absurd h hxm
      · have hxc : x ≠ c := (Finset.mem_erase.mp h).1
        have hxS : x ∈ C ∪ B := Finset.mem_of_mem_erase h
        have hxlt : x < c := lt_of_le_of_ne (hSle x hxS) hxc
        have hrk : rk (insert (m + 1) (C.erase c) ∪ B) x = rk (C ∪ B) x := by
          rw [hS, rk_insert_of_lt (by omega), rk_erase_of_lt hxlt]
        have e1 := ind_move (C := C) hxm hxc
        unfold F
        omega

end SGCrit.QGXG
