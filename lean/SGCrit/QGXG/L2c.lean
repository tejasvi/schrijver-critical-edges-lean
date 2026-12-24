import SGCrit.QGXG.L2b

/-!
# Section 9: Lemma 9.4

The two sub-cases of the third case (`L2_case3A`: the predecessor `u` of `c = max C` lies in `C`; `L2_case3B`: it lies
in `B`), and Lemma 9.4 (`L2`).
-/

namespace SGCrit.QGXG

theorem L2_case3A {m k : ℕ} {C B : Finset ℕ} {P : List (ℕ × ℕ)} {u b : ℕ} (hk : 2 ≤ k) (hm : 2 * k + 1 ≤ m)
    (hp : IsPair m k C B) (hcs : CS (m + 1) k C B P) (hd : ∀ p ∈ P, p.2 ≤ m)
    (hF : ∀ x ∈ C ∪ B, ∀ y ∈ C ∪ B, F C B P x % 2 = F C B P y % 2) (h1 : 1 ∉ C)
    (H : Case3 k C B P (C.sup id) u b) (huC : u ∈ C) :
    AlmostInter (m + 1) k (insert (m + 1) (C.erase (C.sup id))) B := by
  have hpair := pair_move_max hk hp h1
  obtain ⟨⟨hCr, hCk, hCs, hCw⟩, hBV, hdisj⟩ := hp
  set c := C.sup id with hc_def
  have hCm : ∀ x ∈ C, x ≤ m := fun x hx => (hCr x hx).2
  have hBm : ∀ x ∈ B, x ≤ m := fun x hx => (hBV.1 x hx).2
  have hpos : ∀ s ∈ C ∪ B, 1 ≤ s := by
    intro s hs
    rcases Finset.mem_union.mp hs with h | h
    · exact (hCr s h).1
    · exact (hBV.1 s h).1
  have hcB : c ∉ B := Finset.disjoint_left.mp hdisj H.cC
  have hbC : b ∉ C := fun h => Finset.disjoint_left.mp hdisj h H.bB
  have hcu : ∀ p ∈ P, p.1 < u := fun p hp => by
    have := hcs.c_mem p hp
    have := H.k_le_u
    omega
  -- the parity at `u` and `c` gives a pair with `d_i > u`
  obtain ⟨q, hqP, huq⟩ : ∃ q ∈ P, u < q.2 := by
    by_contra hcon
    push Not at hcon
    have hDu : cD P u = P.length := cD_all hcon
    have hCu : cC P u = 0 := cC_none hcu
    have hDc : cD P c = P.length := cD_all (fun p hp => le_of_lt (H.d_lt p hp))
    have hCc : cC P c = 0 := cC_none (fun p hp => lt_trans (hcu p hp) H.u_lt)
    have hiu : ind C u = 1 := by simp [ind, huC]
    have hic : ind C c = 1 := by simp [ind, H.cC]
    have hFuc := hF u H.uS c (Finset.mem_union_left _ H.cC)
    unfold F at hFuc
    have := H.rk_c
    have := H.rk_u
    omega
  have hq1 : q.1 = 1 := H.prof q hqP huq
  obtain ⟨P', hPeq⟩ := head_of_fst_one hcs.c_lt (fun p hp => (hcs.c_mem p hp).1) hqP hq1
  subst hPeq
  have hcs1 : CS (m + 1) k C B P' := hcs.tail
  have hP'1 : ∀ p ∈ P', 1 < p.1 := by
    have h' := hcs.c_lt
    rw [List.map_cons, List.pairwise_cons] at h'
    intro p hp
    have := h'.1 p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
    omega
  have hP'u : ∀ p ∈ P', p.2 ≤ u := by
    intro p hp
    by_contra hcon
    have := H.prof p (List.mem_cons_of_mem _ hp) (by omega)
    have := hP'1 p hp
    omega
  have hdmem : ∀ p ∈ P', p.2 ≤ m := fun p hp => hd p (List.mem_cons_of_mem _ hp)
  have hcs2 := cs_move hcs1 H.cC (fun p hp => Or.inl (le_of_lt (H.d_lt p (List.mem_cons_of_mem _ hp)))) hdmem
    (by have := H.k_le_u; have := H.u_lt; have := hCm c H.cC; omega) hCm
  refine ⟨hpair, P', hcs2, (altOK_iff_F hpair hcs2).mpr ?_⟩
  have hS := union_move (C := C) (B := B) (m := m + 1) hcB
  have hcard' : (insert (m + 1) (C.erase c) ∪ B).card = 2 * k := hpair.card_union
  have hlen : (q :: P').length = P'.length + 1 := List.length_cons
  have hbm := hBm b H.bB
  have hcm := hCm c H.cC
  have hD1 : cD P' (m + 1) = P'.length := cD_all (fun p hp => by have := hdmem p hp; omega)
  have hC1 : cC P' (m + 1) = 0 := cC_none (fun p hp => by have := hcs1.c_mem p hp; omega)
  have hDc : cD (q :: P') c = (q :: P').length := cD_all (fun p hp => le_of_lt (H.d_lt p hp))
  have hCc : cC (q :: P') c = 0 := cC_none (fun p hp => lt_trans (hcu p hp) H.u_lt)
  have hDb : cD (q :: P') b = (q :: P').length :=
    cD_all (fun p hp => by have := H.d_lt p hp; have := H.c_lt_b; omega)
  have hCb : cC (q :: P') b = 0 := cC_none (fun p hp => by have := hcu p hp; have := H.u_lt; have := H.c_lt_b; omega)
  have hD1b : cD P' b = P'.length :=
    cD_all (fun p hp => by have := hP'u p hp; have := H.u_lt; have := H.c_lt_b; omega)
  have hC1b : cC P' b = 0 :=
    cC_none (fun p hp => by have := hcu p (List.mem_cons_of_mem _ hp); have := H.u_lt; have := H.c_lt_b; omega)
  have hr2 : rk (insert (m + 1) (C.erase c) ∪ B) (m + 1) = 2 * k := by
    rw [rk_max, hcard']
    intro s hs
    rw [hS] at hs
    rcases Finset.mem_insert.mp hs with h | h
    · omega
    · rcases Finset.mem_union.mp (Finset.mem_of_mem_erase h) with h' | h'
      · have := hCm s h'
        omega
      · have := hBm s h'
        omega
  have hrb : rk (insert (m + 1) (C.erase c) ∪ B) b + 1 = 2 * k := by
    rw [hS, rk_insert_of_lt (by omega), rk_erase_of_le (Finset.mem_union_left _ H.cC) (le_of_lt H.c_lt_b)]
    exact H.rk_b
  apply const_transfer (swapTo (m + 1) c) 0 _ _ hF
  · intro x hx
    by_cases hxm : x = m + 1
    · rw [hxm, swapTo_eq]
      exact Finset.mem_union_left _ H.cC
    · rw [swapTo_ne hxm]
      rw [hS] at hx
      rcases Finset.mem_insert.mp hx with h | h
      · exact absurd h hxm
      · exact Finset.mem_of_mem_erase h
  · intro x hx
    by_cases hxm : x = m + 1
    · rw [hxm, swapTo_eq]
      have e1 : ind (insert (m + 1) (C.erase c)) (m + 1) = 1 := ind_move_top
      have e2 : ind C c = 1 := by simp [ind, H.cC]
      have := H.rk_c
      unfold F
      omega
    · rw [swapTo_ne hxm]
      rw [hS] at hx
      rcases Finset.mem_insert.mp hx with h | h
      · exact absurd h hxm
      · have hxc : x ≠ c := (Finset.mem_erase.mp h).1
        have hxS : x ∈ C ∪ B := Finset.mem_of_mem_erase h
        have e1 := ind_move (C := C) hxm hxc
        by_cases hxb : x = b
        · rw [hxb] at e1 ⊢
          have e2 : ind C b = 0 := by simp [ind, hbC]
          have := H.rk_b
          unfold F
          omega
        · have hxlt : x < c := by
            rcases H.top x hxS with h' | h'
            · exact lt_of_le_of_ne h' hxc
            · exact absurd h' hxb
          have hxu : x ≤ u := H.below x hxS hxlt
          have hx1 : x ≠ 1 := fun h' => H.one (h' ▸ hxS)
          have hx2 : 2 ≤ x := by
            have := hpos x hxS
            omega
          have hrk : rk (insert (m + 1) (C.erase c) ∪ B) x = rk (C ∪ B) x := by
            rw [hS, rk_insert_of_lt (by omega), rk_erase_of_lt hxlt]
          have hD : cD (q :: P') x = cD P' x := by
            rw [cD_cons']
            have : ¬ q.2 ≤ x := by omega
            simp [this]
          have hC : cC (q :: P') x = cC P' x := by
            rw [cC_cons']
            have : ¬ x ≤ q.1 := by omega
            simp [this]
          unfold F
          omega

theorem L2_case3B {m k : ℕ} {C B : Finset ℕ} {P : List (ℕ × ℕ)} {u b : ℕ} (hk : 2 ≤ k) (hm : 2 * k + 1 ≤ m)
    (hp : IsPair m k C B) (hcs : CS (m + 1) k C B P) (hd : ∀ p ∈ P, p.2 ≤ m)
    (hF : ∀ x ∈ C ∪ B, ∀ y ∈ C ∪ B, F C B P x % 2 = F C B P y % 2) (h1 : 1 ∉ C)
    (H : Case3 k C B P (C.sup id) u b) (huB : u ∈ B) :
    AlmostInter (m + 1) k (insert (m + 1) (C.erase (C.sup id))) B := by
  have hpair := pair_move_max hk hp h1
  obtain ⟨⟨hCr, hCk, hCs, hCw⟩, hBV, hdisj⟩ := hp
  set c := C.sup id with hc_def
  have hCm : ∀ x ∈ C, x ≤ m := fun x hx => (hCr x hx).2
  have hBm : ∀ x ∈ B, x ≤ m := fun x hx => (hBV.1 x hx).2
  have hpos : ∀ s ∈ C ∪ B, 1 ≤ s := by
    intro s hs
    rcases Finset.mem_union.mp hs with h | h
    · exact (hCr s h).1
    · exact (hBV.1 s h).1
  have hcB : c ∉ B := Finset.disjoint_left.mp hdisj H.cC
  have hbC : b ∉ C := fun h => Finset.disjoint_left.mp hdisj h H.bB
  have huC : u ∉ C := fun h => Finset.disjoint_left.mp hdisj h huB
  have hcu : ∀ p ∈ P, p.1 < u := fun p hp => by
    have := hcs.c_mem p hp
    have := H.k_le_u
    omega
  -- no `d_i` lies above `u`: their number is even and at most one
  have hcount_le : P.countP (fun p => decide (u < p.2)) ≤ 1 := by
    calc P.countP (fun p => decide (u < p.2)) ≤ P.countP (fun p => decide (p.1 = 1)) := by
          apply List.countP_mono_left
          intro p hp h
          simp only [decide_eq_true_eq] at h ⊢
          exact H.prof p hp h
      _ ≤ 1 := count_fst_le_one hcs.c_lt 1
  have hsum := cD_add P u
  have hpar : (P.length - cD P u) % 2 = 0 := by
    have hCu : cC P u = 0 := cC_none hcu
    have hDc : cD P c = P.length := cD_all (fun p hp => le_of_lt (H.d_lt p hp))
    have hCc : cC P c = 0 := cC_none (fun p hp => lt_trans (hcu p hp) H.u_lt)
    have hiu : ind C u = 0 := by simp [ind, huC]
    have hic : ind C c = 1 := by simp [ind, H.cC]
    have hFuc := hF u H.uS c (Finset.mem_union_left _ H.cC)
    unfold F at hFuc
    have := H.rk_c
    have := H.rk_u
    omega
  have hzero : P.countP (fun p => decide (u < p.2)) = 0 := by omega
  have hPu : ∀ p ∈ P, p.2 < u := by
    intro p hp
    have h0 := List.countP_eq_zero.mp hzero p hp
    simp only [decide_eq_true_eq, not_lt] at h0
    have h2 := (hcs.notin p hp).2.2.2
    have hne : p.2 ≠ u := fun h => h2 (h ▸ huB)
    omega
  -- no pair has `c_i = 1`
  have hP2 : ∀ p ∈ P, 2 ≤ p.1 := by
    intro p hp
    by_contra hcon
    have hp1 : p.1 = 1 := by
      have := (hcs.c_mem p hp).1
      omega
    have hsub : ({u, b} : Finset ℕ) ⊆ B.filter (fun z => inDC p.1 p.2 z) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨huB, Or.inl (le_of_lt (hPu p hp))⟩
      · exact Finset.mem_filter.mpr ⟨H.bB, Or.inl (by have := H.d_lt p hp; have := H.c_lt_b; omega)⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair (by have := H.u_lt; have := H.c_lt_b; omega), hcs.cntB p hp] at hle
    omega
  have hcs1 := cs_move hcs H.cC (fun p hp => Or.inl (le_of_lt (H.d_lt p hp))) hd
    (by have := H.k_le_u; have := H.u_lt; have := hCm c H.cC; omega) hCm
  have hC'1 : (insert (m + 1) (C.erase c)).filter (fun z => inDC 1 c z) = {m + 1} := by
    ext z
    rw [Finset.mem_filter, Finset.mem_singleton, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨h | ⟨hzc, hzC⟩, hz⟩
      · exact h
      · exfalso
        have hz' : c ≤ z ∨ z ≤ 1 := hz
        have hzle := H.le_c z hzC
        have hz1 : z ≠ 1 := fun h' => H.one (Finset.mem_union_left _ (h' ▸ hzC))
        have hzpos := (hCr z hzC).1
        omega
    · rintro rfl
      exact ⟨Or.inl rfl, Or.inl (by have := hCm c H.cC; omega)⟩
  have hB'1 : B.filter (fun z => inDC 1 c z) = {b} := by
    ext z
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hz, hz''⟩
      have hz' : c ≤ z ∨ z ≤ 1 := hz''
      rcases H.top z (Finset.mem_union_right _ hz) with h | h
      · exfalso
        have hzc : z ≠ c := fun h' => hcB (h' ▸ hz)
        have hz1 : z ≠ 1 := fun h' => H.one (Finset.mem_union_right _ (h' ▸ hz))
        have hzpos := (hBV.1 z hz).1
        omega
      · exact h
    · rintro rfl
      exact ⟨H.bB, Or.inl (le_of_lt H.c_lt_b)⟩
  have hcs2 : CS (m + 1) k (insert (m + 1) (C.erase c)) B ((1, c) :: P) := by
    apply hcs1.cons
    · intro p hp
      have := hP2 p hp
      omega
    · exact fun p hp => H.d_lt p hp
    · omega
    · constructor
      · have := H.k_le_u
        have := H.u_lt
        omega
      · have := hCm c H.cC
        omega
    · refine ⟨?_, fun h => H.one (Finset.mem_union_right _ h), ?_, hcB⟩
      · rw [Finset.mem_insert, Finset.mem_erase]
        rintro (h | ⟨-, h⟩)
        · omega
        · exact H.one (Finset.mem_union_left _ h)
      · rw [Finset.mem_insert, Finset.mem_erase]
        rintro (h | ⟨h, -⟩)
        · have := hCm c H.cC
          omega
        · exact h rfl
    · rw [hC'1, Finset.card_singleton]
    · rw [hB'1, Finset.card_singleton]
  refine ⟨hpair, (1, c) :: P, hcs2, (altOK_iff_F hpair hcs2).mpr ?_⟩
  have hS := union_move (C := C) (B := B) (m := m + 1) hcB
  have hcard' : (insert (m + 1) (C.erase c) ∪ B).card = 2 * k := hpair.card_union
  have hbm := hBm b H.bB
  have hcm := hCm c H.cC
  have hD1 : cD P (m + 1) = P.length := cD_all (fun p hp => by have := hd p hp; omega)
  have hC1 : cC P (m + 1) = 0 := cC_none (fun p hp => by have := hcs.c_mem p hp; omega)
  have hDc : cD P c = P.length := cD_all (fun p hp => le_of_lt (H.d_lt p hp))
  have hCc : cC P c = 0 := cC_none (fun p hp => lt_trans (hcu p hp) H.u_lt)
  have hDb : cD P b = P.length := cD_all (fun p hp => by have := H.d_lt p hp; have := H.c_lt_b; omega)
  have hCb : cC P b = 0 := cC_none (fun p hp => by have := hcu p hp; have := H.u_lt; have := H.c_lt_b; omega)
  have hr2 : rk (insert (m + 1) (C.erase c) ∪ B) (m + 1) = 2 * k := by
    rw [rk_max, hcard']
    intro s hs
    rw [hS] at hs
    rcases Finset.mem_insert.mp hs with h | h
    · omega
    · rcases Finset.mem_union.mp (Finset.mem_of_mem_erase h) with h' | h'
      · have := hCm s h'
        omega
      · have := hBm s h'
        omega
  have hrb : rk (insert (m + 1) (C.erase c) ∪ B) b + 1 = 2 * k := by
    rw [hS, rk_insert_of_lt (by omega), rk_erase_of_le (Finset.mem_union_left _ H.cC) (le_of_lt H.c_lt_b)]
    exact H.rk_b
  apply const_transfer (swapTo (m + 1) c) 0 _ _ hF
  · intro x hx
    by_cases hxm : x = m + 1
    · rw [hxm, swapTo_eq]
      exact Finset.mem_union_left _ H.cC
    · rw [swapTo_ne hxm]
      rw [hS] at hx
      rcases Finset.mem_insert.mp hx with h | h
      · exact absurd h hxm
      · exact Finset.mem_of_mem_erase h
  · intro x hx
    by_cases hxm : x = m + 1
    · rw [hxm, swapTo_eq]
      have e1 : ind (insert (m + 1) (C.erase c)) (m + 1) = 1 := ind_move_top
      have e2 : ind C c = 1 := by simp [ind, H.cC]
      have e3 := cD_cons 1 c P (m + 1)
      have e4 := cC_cons 1 c P (m + 1)
      have e5 : (if c ≤ m + 1 then 1 else 0) = 1 := by simp; omega
      have e6 : (if m + 1 ≤ 1 then 1 else 0) = 0 := by simp; omega
      have := H.rk_c
      unfold F
      omega
    · rw [swapTo_ne hxm]
      rw [hS] at hx
      rcases Finset.mem_insert.mp hx with h | h
      · exact absurd h hxm
      · have hxc : x ≠ c := (Finset.mem_erase.mp h).1
        have hxS : x ∈ C ∪ B := Finset.mem_of_mem_erase h
        have e1 := ind_move (C := C) hxm hxc
        by_cases hxb : x = b
        · rw [hxb] at e1 ⊢
          have e2 : ind C b = 0 := by simp [ind, hbC]
          have e3 := cD_cons 1 c P b
          have e4 := cC_cons 1 c P b
          have e5 : (if c ≤ b then 1 else 0) = 1 := by simp; exact le_of_lt H.c_lt_b
          have e6 : (if b ≤ 1 then 1 else 0) = 0 := by simp; have := H.c_lt_b; have := H.u_lt; omega
          have := H.rk_b
          unfold F
          omega
        · have hxlt : x < c := by
            rcases H.top x hxS with h' | h'
            · exact lt_of_le_of_ne h' hxc
            · exact absurd h' hxb
          have hx1 : x ≠ 1 := fun h' => H.one (h' ▸ hxS)
          have hx2 : 2 ≤ x := by
            have := hpos x hxS
            omega
          have hrk : rk (insert (m + 1) (C.erase c) ∪ B) x = rk (C ∪ B) x := by
            rw [hS, rk_insert_of_lt (by omega), rk_erase_of_lt hxlt]
          have e3 := cD_cons 1 c P x
          have e4 := cC_cons 1 c P x
          have e5 : (if c ≤ x then 1 else 0) = 0 := by simp; omega
          have e6 : (if x ≤ 1 then 1 else 0) = 0 := by simp; omega
          unfold F
          omega

/-- **Lemma 9.4.** Let `n ≥ 2k + 2` (here `n = m + 1`). If `(C, B)` is almost-interlacing in `C_{n-1}`, then
`(cl(C, n), B)` is almost-interlacing in `C_n`. -/
theorem L2 {m k : ℕ} (hk : 2 ≤ k) (hm : 2 * k + 1 ≤ m) {C B : Finset ℕ} (h : AlmostInter m k C B) :
    AlmostInter (m + 1) k (cl C (m + 1)) B := by
  obtain ⟨hp, P, hP⟩ := h
  obtain ⟨hpS', ⟨hcs, halt⟩, hd⟩ := L1 hp hP
  have hF := (altOK_iff_F hpS' hcs).mp halt
  unfold cl core
  by_cases h1 : 1 ∈ C
  · rw [ite_eq_left h1]
    exact L2_case1 hk hm hp hcs hd hF h1
  · rw [ite_eq_right h1]
    by_cases hB : ∀ b ∈ B, b ≤ C.sup id
    · exact L2_case2 hk hm hp hcs hd hF h1 hB
    · push Not at hB
      obtain ⟨b, hbB, hbc⟩ := hB
      obtain ⟨u, H⟩ := case3_setup hk hp hcs hF h1 hbB hbc
      rcases Finset.mem_union.mp H.uS with huC | huB
      · exact L2_case3A hk hm hp hcs hd hF h1 H huC
      · exact L2_case3B hk hm hp hcs hd hF h1 H huB

end SGCrit.QGXG
