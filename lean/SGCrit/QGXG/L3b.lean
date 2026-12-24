import SGCrit.QGXG.L3

/-!
# Section 9: Lemma 9.5 (the case `1 ∈ B`) and Corollary 9.6
-/

namespace SGCrit.QGXG

theorem L3_case1 {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 2 ≤ n) {A B : Finset ℕ} {P : List (ℕ × ℕ)}
    (hp : IsPair n k A B) (hcs : CS n k A B P) (hF : ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, F A B P x % 2 = F A B P y % 2)
    (hnA : n ∈ A) (hn1 : n - 1 ∉ A ∪ B) (hB : IsV (n - 2) k B) (h1 : 1 ∈ B) :
    AlmostInter n k A (insert (n - 1) (B.erase 1)) := by
  have hcard := hp.card_union
  obtain ⟨hAV, hBV, hdisj⟩ := hp
  have hpS : IsPair n k A B := ⟨hAV, hBV, hdisj⟩
  have hBr : ∀ x ∈ B, 1 ≤ x ∧ x ≤ n - 2 := hB.1
  have hAr : ∀ x ∈ A, 1 ≤ x ∧ x ≤ n := hAV.1
  have hn2B : n - 2 ∉ B := fun h => hB.2.2.2 ⟨h, h1⟩
  have h1A : 1 ∉ A := fun h => Finset.disjoint_left.mp hdisj h h1
  have hnB : n ∉ B := Finset.disjoint_left.mp hdisj hnA
  have hn1A : n - 1 ∉ A := fun h => hn1 (Finset.mem_union_left _ h)
  have hn1B : n - 1 ∉ B := fun h => hn1 (Finset.mem_union_right _ h)
  have hBle : ∀ x ∈ B, x ≤ n - 3 := by
    intro x hx
    have := hBr x hx
    have : x ≠ n - 2 := fun h => hn2B (h ▸ hx)
    omega
  have hpos : ∀ s ∈ A ∪ B, 1 ≤ s := by
    intro s hs
    rcases Finset.mem_union.mp hs with h | h
    · exact (hAr s h).1
    · exact (hBr s h).1
  have h1S : 1 ∈ A ∪ B := Finset.mem_union_right _ h1
  have hnS : n ∈ A ∪ B := Finset.mem_union_left _ hnA
  -- the predecessor `u` of `n`
  have hT : ((A ∪ B).filter (fun z => z < n)).Nonempty := ⟨1, Finset.mem_filter.mpr ⟨h1S, by omega⟩⟩
  set u := ((A ∪ B).filter (fun z => z < n)).max' hT with hu_def
  have huT : u ∈ (A ∪ B).filter (fun z => z < n) := Finset.max'_mem _ hT
  rw [Finset.mem_filter] at huT
  have hbelow : ∀ s ∈ A ∪ B, s < n → s ≤ u := fun s hs h =>
    Finset.le_max' _ s (Finset.mem_filter.mpr ⟨hs, h⟩)
  -- every `d_i` lies below `u` (Lemma 9.2)
  have hdu : ∀ p ∈ P, p.2 < u := by
    intro p hp
    obtain ⟨b', hb'B, hdb'⟩ := (profile hpS hcs hp).2.1
    have := hbelow b' (Finset.mem_union_right _ hb'B) (by have := hBle b' hb'B; omega)
    have h2 := hcs.notin p hp
    have hne : p.2 ≠ u := by
      intro h
      rcases Finset.mem_union.mp huT.1 with h' | h'
      · exact h2.2.2.1 (h ▸ h')
      · exact h2.2.2.2 (h ▸ h')
    omega
  have hcu : ∀ p ∈ P, p.1 < u := fun p hp => lt_trans (hcs.lt p hp) (hdu p hp)
  have hno : ∀ s ∈ A ∪ B, ¬ (u < s ∧ s < n) := by
    rintro s hs ⟨h1', h2'⟩
    have := hbelow s hs h2'
    omega
  have hrkn := rk_gap_lt hnS huT.2 hno
  have hDn : cD P n = P.length := cD_all (fun p hp => by have := hdu p hp; omega)
  have hCn : cC P n = 0 := cC_none (fun p hp => by have := hcu p hp; omega)
  -- `u ∈ B`
  have huB : u ∈ B := by
    rcases Finset.mem_union.mp huT.1 with huA | huB
    · exfalso
      have hFu := hF u huT.1 n hnS
      have e1 : ind A u = 1 := by simp [ind, huA]
      have e2 : ind A n = 1 := by simp [ind, hnA]
      have e3 : cD P u = P.length := cD_all (fun p hp => le_of_lt (hdu p hp))
      have e5 : cC P u = 0 := cC_none hcu
      unfold F at hFu
      omega
    · exact huB
  have hun : u ≤ n - 3 := hBle u huB
  have hn2A : n - 2 ∉ A := by
    intro h
    have := hbelow (n - 2) (Finset.mem_union_left _ h) (by omega)
    omega
  -- the new pair
  set B' := insert (n - 1) (B.erase 1) with hB'_def
  have hV : IsV n k B' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · omega
      · have := hBr x (Finset.mem_of_mem_erase hx)
        omega
    · rw [Finset.card_insert_of_notMem (fun h => hn1B (Finset.mem_of_mem_erase h)), Finset.card_erase_of_mem h1,
        hBV.2.1]
      omega
    · intro x hx hx1
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rcases Finset.mem_insert.mp hx1 with h | h
        · omega
        · have := hBr _ (Finset.mem_of_mem_erase h)
          omega
      · have hxB := Finset.mem_of_mem_erase hx
        rcases Finset.mem_insert.mp hx1 with h | h
        · have := hBle x hxB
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
  have hcs1 : CS n k A B' P := cs_moveB hcs h1 hn1B (fun p hp => Or.inr (hcs.c_mem p hp).1)
    (fun p hp => Or.inl (by have := hdu p hp; omega))
    (fun p hp => ⟨by have := hcu p hp; omega, by have := hdu p hp; omega⟩)
  have hA1 : A.filter (fun z => inDC 1 (n - 2) z) = {n} := by
    ext z
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hz, hz''⟩
      have hz' : n - 2 ≤ z ∨ z ≤ 1 := hz''
      have hzr := hAr z hz
      have hz1 : z ≠ 1 := fun h => h1A (h ▸ hz)
      have hz2 : z ≠ n - 2 := fun h => hn2A (h ▸ hz)
      have hz3 : z ≠ n - 1 := fun h => hn1A (h ▸ hz)
      omega
    · rintro rfl
      exact ⟨hnA, Or.inl (by omega)⟩
  have hB1 : B'.filter (fun z => inDC 1 (n - 2) z) = {n - 1} := by
    ext z
    rw [Finset.mem_filter, Finset.mem_singleton, hB'_def, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨h | ⟨hz1, hzB⟩, hz''⟩
      · exact h
      · exfalso
        have hz' : n - 2 ≤ z ∨ z ≤ 1 := hz''
        have := hBle z hzB
        have := (hBr z hzB).1
        omega
    · rintro rfl
      exact ⟨Or.inl rfl, Or.inl (by omega)⟩
  have hc2 : ∀ p ∈ P, 2 ≤ p.1 := by
    intro p hp
    have := (hcs.c_mem p hp).1
    have h' := (hcs.notin p hp).2.1
    have : p.1 ≠ 1 := fun h => h' (h ▸ h1)
    omega
  have hcs2 : CS n k A B' ((1, n - 2) :: P) := by
    apply hcs1.cons
    · intro p hp
      have := hc2 p hp
      omega
    · intro p hp
      have := hdu p hp
      omega
    · omega
    · omega
    · refine ⟨h1A, ?_, hn2A, ?_⟩
      · rw [hB'_def, Finset.mem_insert, Finset.mem_erase]
        rintro (h | ⟨h, -⟩)
        · omega
        · exact h rfl
      · rw [hB'_def, Finset.mem_insert, Finset.mem_erase]
        rintro (h | ⟨-, h⟩)
        · omega
        · exact hn2B h
    · rw [hA1, Finset.card_singleton]
    · rw [hB1, Finset.card_singleton]
  refine ⟨hpair, (1, n - 2) :: P, hcs2, (altOK_iff_F hpair hcs2).mpr ?_⟩
  have hS : A ∪ B' = insert (n - 1) ((A ∪ B).erase 1) := union_moveB h1A
  have hcard' : (A ∪ B').card = 2 * k := hpair.card_union
  have hnS' : n ∈ A ∪ B' := Finset.mem_union_left _ hnA
  have hr1 : rk (A ∪ B') (n - 1) + 1 = 2 * k := by
    rw [← rk_erase_of_lt (a := n) (by omega), rk_max, Finset.card_erase_add_one hnS', hcard']
    intro s hs
    have hsn := (Finset.mem_erase.mp hs).1
    have hsS := Finset.mem_of_mem_erase hs
    rw [hS] at hsS
    rcases Finset.mem_insert.mp hsS with h | h
    · omega
    · have hs' := Finset.mem_of_mem_erase h
      rcases Finset.mem_union.mp hs' with h' | h'
      · have := (hAr s h').2
        omega
      · have := hBle s h'
        omega
  have hr2 : rk (A ∪ B) 1 = 1 := rk_min h1S hpos
  have hSle : ∀ s ∈ A ∪ B, s ≤ n := by
    intro s hs
    rcases Finset.mem_union.mp hs with h' | h'
    · exact (hAr s h').2
    · have := hBle s h'
      omega
  have hr3 : rk (A ∪ B') n = 2 * k := by
    rw [rk_max, hcard']
    intro s hs
    rw [hS] at hs
    rcases Finset.mem_insert.mp hs with h | h
    · omega
    · exact hSle s (Finset.mem_of_mem_erase h)
  have hr4 : rk (A ∪ B) n = 2 * k := by rw [rk_max hSle, hcard]
  have hDn1 : cD P (n - 1) = P.length := cD_all (fun p hp => by have := hdu p hp; omega)
  have hCn1 : cC P (n - 1) = 0 := cC_none (fun p hp => by have := hcu p hp; omega)
  have hD1 : cD P 1 = 0 := cD_none (fun p hp => by have := hcs.d_mem p hp; omega)
  have hC1 : cC P 1 = P.length := cC_all (fun p hp => (hcs.c_mem p hp).1)
  apply const_transfer (swapTo (n - 1) 1) 1 _ _ hF
  · intro x hx
    by_cases hxm : x = n - 1
    · rw [hxm, swapTo_eq]
      exact h1S
    · rw [swapTo_ne hxm]
      rw [hS] at hx
      rcases Finset.mem_insert.mp hx with h | h
      · exact absurd h hxm
      · exact Finset.mem_of_mem_erase h
  · intro x hx
    by_cases hxm : x = n - 1
    · rw [hxm, swapTo_eq]
      have e1 : ind A (n - 1) = 0 := by simp [ind, hn1A]
      have e2 : ind A 1 = 0 := by simp [ind, h1A]
      have e3 := cD_cons 1 (n - 2) P (n - 1)
      have e4 := cC_cons 1 (n - 2) P (n - 1)
      have e5 : (if n - 2 ≤ n - 1 then 1 else 0) = 1 := by simp; omega
      have e6 : (if n - 1 ≤ 1 then 1 else 0) = 0 := by simp; omega
      unfold F
      omega
    · rw [swapTo_ne hxm]
      rw [hS] at hx
      rcases Finset.mem_insert.mp hx with h | h
      · exact absurd h hxm
      · have hx1 : x ≠ 1 := (Finset.mem_erase.mp h).1
        have hxS : x ∈ A ∪ B := Finset.mem_of_mem_erase h
        by_cases hxn : x = n
        · rw [hxn]
          have e3 := cD_cons 1 (n - 2) P n
          have e4 := cC_cons 1 (n - 2) P n
          have e5 : (if n - 2 ≤ n then 1 else 0) = 1 := by simp
          have e6 : (if n ≤ 1 then 1 else 0) = 0 := by simp; omega
          unfold F
          omega
        · have hxu : x ≤ u := hbelow x hxS (lt_of_le_of_ne (hSle x hxS) hxn)
          have hx2 : 2 ≤ x := by
            have := hpos x hxS
            omega
          have hrk : rk (A ∪ B') x + 1 = rk (A ∪ B) x := by
            rw [hS, rk_insert_of_lt (by omega)]
            exact rk_erase_of_le h1S (by omega)
          have e3 := cD_cons 1 (n - 2) P x
          have e4 := cC_cons 1 (n - 2) P x
          have e5 : (if n - 2 ≤ x then 1 else 0) = 0 := by simp; omega
          have e6 : (if x ≤ 1 then 1 else 0) = 0 := by simp; omega
          unfold F
          omega

/-- **Lemma 9.5.** Let `n ≥ 2k + 2`, and let `(A, B)` be almost-interlacing in `C_n` with `n ∈ A`, `n - 1 ∉ A ∪ B` and
`B ∈ V(n - 2, k)`. Then `(A, cl(B, n - 1))` is almost-interlacing in `C_n`. -/
theorem L3 {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 2 ≤ n) {A B : Finset ℕ} (h : AlmostInter n k A B)
    (hnA : n ∈ A) (hn1 : n - 1 ∉ A ∪ B) (hB : IsV (n - 2) k B) : AlmostInter n k A (cl B (n - 1)) := by
  obtain ⟨hp, P, hcs, halt⟩ := h
  have hF := (altOK_iff_F hp hcs).mp halt
  unfold cl core
  by_cases h1 : 1 ∈ B
  · rw [ite_eq_left h1]
    exact L3_case1 hk hn hp hcs hF hnA hn1 hB h1
  · rw [ite_eq_right h1]
    exact L3_case2 hk hn hp hcs hF hnA hn1 hB

/-- `m ∉ core(C)` for a vertex `C` of `SG(m,k)`. -/
theorem not_mem_core {m k : ℕ} {C : Finset ℕ} (hC : IsV m k C) : m ∉ core C := by
  unfold core
  by_cases h1 : 1 ∈ C
  · rw [ite_eq_left h1]
    intro h
    exact hC.2.2.2 ⟨Finset.mem_of_mem_erase h, h1⟩
  · rw [ite_eq_right h1]
    intro h
    have hmC := Finset.mem_of_mem_erase h
    have hne := (Finset.mem_erase.mp h).1
    have hle : m ≤ C.sup id := Finset.le_sup (f := id) hmC
    have hne' : C.Nonempty := ⟨m, hmC⟩
    have hmax := (sup_facts hne').1
    have := (hC.1 _ hmax).2
    omega

/-- **Corollary 9.6.** Let `n ≥ 2k + 2` (here `n = m + 1`). If `(C, Z)` is almost-interlacing in `C_{n-1}` and
`Z ∈ V(n - 2, k)`, then `(cl(C, n), cl(Z, n - 1))` is almost-interlacing in `C_n`. -/
theorem cor_L3 {m k : ℕ} (hk : 2 ≤ k) (hm : 2 * k + 1 ≤ m) {C Z : Finset ℕ} (h : AlmostInter m k C Z)
    (hZ : IsV (m - 1) k Z) : AlmostInter (m + 1) k (cl C (m + 1)) (cl Z m) := by
  have h2 := L2 hk hm h
  have hm1 : m + 1 - 1 = m := by omega
  have hm2 : m + 1 - 2 = m - 1 := by omega
  have hnot : m + 1 - 1 ∉ cl C (m + 1) ∪ Z := by
    rw [hm1]
    intro hx
    rcases Finset.mem_union.mp hx with h' | h'
    · rcases Finset.mem_insert.mp h' with h'' | h''
      · omega
      · exact not_mem_core h.1.1 h''
    · have := (hZ.1 m h').2
      omega
  have h3 := L3 (n := m + 1) hk (by omega) h2 (Finset.mem_insert_self _ _) hnot (by rw [hm2]; exact hZ)
  rw [hm1] at h3
  exact h3

end SGCrit.QGXG
