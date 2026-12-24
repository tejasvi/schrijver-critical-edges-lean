import SGCrit.QGXG.L2c

/-!
# Section 9: Lemma 9.5 and Corollary 9.6

Lemma 9.5 (`L3`): let `n ≥ 2k + 2` and let `(A, B)` be almost-interlacing in `C_n` with `n ∈ A`, `n - 1 ∉ A ∪ B` and
`B ∈ V(n - 2, k)`; then `(A, cl(B, n - 1))` is almost-interlacing in `C_n`. This file proves the case `1 ∉ B`, where the
alternator is kept (`L3_case2`); the case `1 ∈ B`, Lemma 9.5 itself and Corollary 9.6 are in `SGCrit.QGXG.L3b`.
-/

namespace SGCrit.QGXG

/-- Moving `a ∈ B` to a position `w ∉ B` keeps a control system when every interval contains `a` and `w` and no
`c_i`, `d_i` equals `w`. -/
theorem cs_moveB {n k : ℕ} {A B : Finset ℕ} {P : List (ℕ × ℕ)} {a w : ℕ} (hcs : CS n k A B P) (ha : a ∈ B)
    (hwB : w ∉ B) (hinta : ∀ p ∈ P, inDC p.1 p.2 a) (hintw : ∀ p ∈ P, inDC p.1 p.2 w)
    (hw : ∀ p ∈ P, p.1 ≠ w ∧ p.2 ≠ w) : CS n k A (insert w (B.erase a)) P := by
  refine ⟨hcs.c_lt, hcs.d_gt, hcs.c_mem, hcs.d_mem, ?_, hcs.cntA, ?_⟩
  · intro p hp
    obtain ⟨n1, n2, n3, n4⟩ := hcs.notin p hp
    obtain ⟨hw1, hw2⟩ := hw p hp
    refine ⟨n1, ?_, n3, ?_⟩
    · rw [Finset.mem_insert, Finset.mem_erase]
      rintro (h | ⟨-, h⟩)
      · exact hw1 h
      · exact n2 h
    · rw [Finset.mem_insert, Finset.mem_erase]
      rintro (h | ⟨-, h⟩)
      · exact hw2 h
      · exact n4 h
  · intro p hp
    have haq : a ∈ B.filter (fun z => inDC p.1 p.2 z) := Finset.mem_filter.mpr ⟨ha, hinta p hp⟩
    have hnot : w ∉ (B.filter (fun z => inDC p.1 p.2 z)).erase a :=
      fun h => hwB (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
    rw [Finset.filter_insert, ite_eq_left (hintw p hp), Finset.filter_erase, Finset.card_insert_of_notMem hnot,
      Finset.card_erase_add_one haq]
    exact hcs.cntB p hp

theorem union_moveB {A B : Finset ℕ} {a w : ℕ} (haA : a ∉ A) :
    A ∪ insert w (B.erase a) = insert w ((A ∪ B).erase a) := by
  ext x
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro (h | h | ⟨h1, h⟩)
    · exact Or.inr ⟨fun h' => haA (h' ▸ h), Or.inl h⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, Or.inr h⟩
  · rintro (h | ⟨h1, h | h⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨h1, h⟩)

theorem L3_case2 {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 2 ≤ n) {A B : Finset ℕ} {P : List (ℕ × ℕ)}
    (hp : IsPair n k A B) (hcs : CS n k A B P) (hF : ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, F A B P x % 2 = F A B P y % 2)
    (hnA : n ∈ A) (hn1 : n - 1 ∉ A ∪ B) (hB : IsV (n - 2) k B) :
    AlmostInter n k A (insert (n - 1) (B.erase (B.sup id))) := by
  have hcard := hp.card_union
  obtain ⟨hAV, hBV, hdisj⟩ := hp
  have hpS : IsPair n k A B := ⟨hAV, hBV, hdisj⟩
  have hBr : ∀ x ∈ B, 1 ≤ x ∧ x ≤ n - 2 := hB.1
  have hAr : ∀ x ∈ A, 1 ≤ x ∧ x ≤ n := hAV.1
  have hne : B.Nonempty := by
    rw [← Finset.card_pos, hBV.2.1]
    omega
  obtain ⟨hbB, hle⟩ := sup_facts hne
  set b := B.sup id with hb_def
  have hbA : b ∉ A := fun h => Finset.disjoint_left.mp hdisj h hbB
  have hnB : n ∉ B := Finset.disjoint_left.mp hdisj hnA
  have hn1A : n - 1 ∉ A := fun h => hn1 (Finset.mem_union_left _ h)
  have hn1B : n - 1 ∉ B := fun h => hn1 (Finset.mem_union_right _ h)
  have hbn := (hBr b hbB).2
  have hpos : ∀ s ∈ A ∪ B, 1 ≤ s := by
    intro s hs
    rcases Finset.mem_union.mp hs with h | h
    · exact (hAr s h).1
    · exact (hBr s h).1
  -- every `d_i` lies below `b` (Lemma 9.2)
  have hdb : ∀ p ∈ P, p.2 < b := by
    intro p hp
    obtain ⟨b', hb'B, hdb'⟩ := (profile hpS hcs hp).2.1
    have h2 := (hcs.notin p hp).2.2.2
    have h3 : p.2 ≠ b := fun h => h2 (h ▸ hbB)
    have := hle b' hb'B
    omega
  have hcb : ∀ p ∈ P, p.1 < b := fun p hp => lt_trans (hcs.lt p hp) (hdb p hp)
  -- no element of `A ∪ B` lies strictly between `b` and `n`
  have htop : ∀ s ∈ A ∪ B, s ≤ b ∨ s = n := by
    intro s hs
    by_contra hcon
    push Not at hcon
    obtain ⟨hsb, hsn⟩ := hcon
    have hsle : s ≤ n := by
      rcases Finset.mem_union.mp hs with h | h
      · exact (hAr s h).2
      · have := (hBr s h).2
        omega
    have hT : ((A ∪ B).filter (fun z => b < z ∧ z < n)).Nonempty :=
      ⟨s, Finset.mem_filter.mpr ⟨hs, hsb, lt_of_le_of_ne hsle hsn⟩⟩
    set a := ((A ∪ B).filter (fun z => b < z ∧ z < n)).max' hT with ha_def
    have haT : a ∈ (A ∪ B).filter (fun z => b < z ∧ z < n) := Finset.max'_mem _ hT
    rw [Finset.mem_filter] at haT
    have haA : a ∈ A := by
      rcases Finset.mem_union.mp haT.1 with h | h
      · exact h
      · have := hle a h
        omega
    have hno : ∀ s' ∈ A ∪ B, ¬ (a < s' ∧ s' < n) := by
      rintro s' hs' ⟨h1', h2'⟩
      have : s' ≤ a := Finset.le_max' _ s' (Finset.mem_filter.mpr ⟨hs', by omega, h2'⟩)
      omega
    have hrk := rk_gap_lt (Finset.mem_union_left _ hnA) haT.2.2 hno
    have hFa := hF a haT.1 n (Finset.mem_union_left _ hnA)
    have e1 : ind A a = 1 := by simp [ind, haA]
    have e2 : ind A n = 1 := by simp [ind, hnA]
    have e3 : cD P a = P.length := cD_all (fun p hp => by have := hdb p hp; omega)
    have e4 : cD P n = P.length := cD_all (fun p hp => by have := hdb p hp; omega)
    have e5 : cC P a = 0 := cC_none (fun p hp => by have := hcb p hp; omega)
    have e6 : cC P n = 0 := cC_none (fun p hp => by have := hcb p hp; omega)
    unfold F at hFa
    omega
  -- the new pair
  set B' := insert (n - 1) (B.erase b) with hB'_def
  have hV : IsV n k B' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · omega
      · have := hBr x (Finset.mem_of_mem_erase hx)
        omega
    · rw [Finset.card_insert_of_notMem (fun h => hn1B (Finset.mem_of_mem_erase h)), Finset.card_erase_of_mem hbB,
        hBV.2.1]
      omega
    · intro x hx hx1
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rcases Finset.mem_insert.mp hx1 with h | h
        · omega
        · have := hBr _ (Finset.mem_of_mem_erase h)
          omega
      · have hxB := Finset.mem_of_mem_erase hx
        have hxb := (Finset.mem_erase.mp hx).1
        rcases Finset.mem_insert.mp hx1 with h | h
        · have := hle x hxB
          omega
        · exact hBV.2.2.1 x hxB (Finset.mem_of_mem_erase h)
    · rintro ⟨h, -⟩
      rcases Finset.mem_insert.mp h with h | h
      · omega
      · exact hnB (Finset.mem_of_mem_erase h)
  have hpair : IsPair n k A B' := by
    refine ⟨hAV, hV, ?_⟩
    rw [hB'_def, Finset.disjoint_insert_right]
    exact ⟨hn1A, Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hdisj⟩
  have hcs' : CS n k A B' P := cs_moveB hcs hbB hn1B (fun p hp => Or.inl (le_of_lt (hdb p hp)))
    (fun p hp => Or.inl (by have := hdb p hp; omega)) (fun p hp => by have := hdb p hp; have := hcb p hp; omega)
  refine ⟨hpair, P, hcs', (altOK_iff_F hpair hcs').mpr ?_⟩
  have hS : A ∪ B' = insert (n - 1) ((A ∪ B).erase b) := union_moveB hbA
  have hcard' : (A ∪ B').card = 2 * k := hpair.card_union
  have hnS' : n ∈ A ∪ B' := Finset.mem_union_left _ hnA
  have hnS : n ∈ A ∪ B := Finset.mem_union_left _ hnA
  have hr1 : rk (A ∪ B') (n - 1) + 1 = 2 * k := by
    rw [← rk_erase_of_lt (a := n) (by omega), rk_max, Finset.card_erase_add_one hnS', hcard']
    intro s hs
    have hsn := (Finset.mem_erase.mp hs).1
    have hsS := Finset.mem_of_mem_erase hs
    rw [hS] at hsS
    rcases Finset.mem_insert.mp hsS with h | h
    · omega
    · rcases htop s (Finset.mem_of_mem_erase h) with h' | h'
      · omega
      · exact absurd h' hsn
  have hr2 : rk (A ∪ B) b + 1 = 2 * k := by
    rw [← rk_erase_of_lt (a := n) (by omega), rk_max, Finset.card_erase_add_one hnS, hcard]
    intro s hs
    rcases htop s (Finset.mem_of_mem_erase hs) with h' | h'
    · exact h'
    · exact absurd h' (Finset.mem_erase.mp hs).1
  have hr3 : rk (A ∪ B') n = 2 * k := by
    rw [rk_max, hcard']
    intro s hs
    rw [hS] at hs
    rcases Finset.mem_insert.mp hs with h | h
    · omega
    · rcases htop s (Finset.mem_of_mem_erase h) with h' | h'
      · omega
      · omega
  have hr4 : rk (A ∪ B) n = 2 * k := by
    rw [rk_max, hcard]
    intro s hs
    rcases htop s hs with h' | h'
    · omega
    · omega
  have hDn1 : cD P (n - 1) = P.length := cD_all (fun p hp => by have := hdb p hp; omega)
  have hCn1 : cC P (n - 1) = 0 := cC_none (fun p hp => by have := hcb p hp; omega)
  have hDb : cD P b = P.length := cD_all (fun p hp => le_of_lt (hdb p hp))
  have hCb : cC P b = 0 := cC_none (fun p hp => hcb p hp)
  apply const_transfer (swapTo (n - 1) b) 0 _ _ hF
  · intro x hx
    by_cases hxm : x = n - 1
    · rw [hxm, swapTo_eq]
      exact Finset.mem_union_right _ hbB
    · rw [swapTo_ne hxm]
      rw [hS] at hx
      rcases Finset.mem_insert.mp hx with h | h
      · exact absurd h hxm
      · exact Finset.mem_of_mem_erase h
  · intro x hx
    by_cases hxm : x = n - 1
    · rw [hxm, swapTo_eq]
      have e1 : ind A (n - 1) = 0 := by simp [ind, hn1A]
      have e2 : ind A b = 0 := by simp [ind, hbA]
      unfold F
      omega
    · rw [swapTo_ne hxm]
      rw [hS] at hx
      rcases Finset.mem_insert.mp hx with h | h
      · exact absurd h hxm
      · have hxb : x ≠ b := (Finset.mem_erase.mp h).1
        have hxS : x ∈ A ∪ B := Finset.mem_of_mem_erase h
        rcases htop x hxS with h' | h'
        · have hxlt : x < b := lt_of_le_of_ne h' hxb
          have hrk : rk (A ∪ B') x = rk (A ∪ B) x := by
            rw [hS, rk_insert_of_lt (by omega), rk_erase_of_lt hxlt]
          unfold F
          omega
        · rw [h']
          unfold F
          omega

end SGCrit.QGXG
