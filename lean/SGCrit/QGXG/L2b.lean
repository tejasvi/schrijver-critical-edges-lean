import SGCrit.QGXG.L2

/-!
# Section 9: Lemma 9.4, the case with an element of `B` above `max C`

Let `(C, B)` be a pair in `C_m` with an alternator `P` (all `d_i ≤ m`), `1 ∉ C`, `c = max C`, and let `b ∈ B` with
`b > c`. Then `b` is the only element of `C ∪ B` above `c` and `1 ∉ C ∪ B` (`case3_setup`, collected in `Case3` with the
predecessor `u` of `c`). The two sub-cases, on whether `u` lies in `C` or in `B`, are in `SGCrit.QGXG.L2c`.
-/

namespace SGCrit.QGXG

theorem sup_facts {C : Finset ℕ} (hne : C.Nonempty) : C.sup id ∈ C ∧ ∀ x ∈ C, x ≤ C.sup id := by
  obtain ⟨c0, hc0, hc0e⟩ := Finset.exists_mem_eq_sup C hne id
  refine ⟨?_, fun x hx => Finset.le_sup (f := id) hx⟩
  rw [hc0e]
  exact hc0

theorem cD_cons' (q : ℕ × ℕ) (P : List (ℕ × ℕ)) (z : ℕ) :
    cD (q :: P) z = cD P z + (if q.2 ≤ z then 1 else 0) := by
  simp [cD, List.countP_cons]

theorem cC_cons' (q : ℕ × ℕ) (P : List (ℕ × ℕ)) (z : ℕ) :
    cC (q :: P) z = cC P z + (if z ≤ q.1 then 1 else 0) := by
  simp [cC, List.countP_cons]

theorem cD_add (P : List (ℕ × ℕ)) (z : ℕ) : cD P z + P.countP (fun p => decide (z < p.2)) = P.length := by
  induction P with
  | nil => simp [cD]
  | cons q P ih =>
    rw [cD_cons', List.countP_cons, List.length_cons]
    split_ifs with h1 h2 <;> simp only [decide_eq_true_eq] at * <;> omega

theorem count_fst_le_one {P : List (ℕ × ℕ)} (h : (P.map Prod.fst).Pairwise (· < ·)) (v : ℕ) :
    P.countP (fun p => decide (p.1 = v)) ≤ 1 := by
  induction P with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.pairwise_cons] at h
    have ih' := ih h.2
    rw [List.countP_cons]
    split_ifs with ha
    · have ha' : a.1 = v := of_decide_eq_true ha
      have h0 : l.countP (fun p => decide (p.1 = v)) = 0 := by
        apply List.countP_eq_zero.mpr
        intro p hp
        have := h.1 p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
        simp only [decide_eq_true_eq]
        omega
      omega
    · omega

theorem head_of_fst_one {P : List (ℕ × ℕ)} (h : (P.map Prod.fst).Pairwise (· < ·)) (h1 : ∀ p ∈ P, 1 ≤ p.1)
    {q : ℕ × ℕ} (hq : q ∈ P) (hq1 : q.1 = 1) : ∃ P', P = q :: P' := by
  cases P with
  | nil => simp at hq
  | cons a l =>
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact ⟨l, rfl⟩
    · rw [List.map_cons, List.pairwise_cons] at h
      have h2 := h.1 q.1 (List.mem_map.mpr ⟨q, hq', rfl⟩)
      have h3 := h1 a (List.mem_cons.mpr (Or.inl rfl))
      omega

theorem CS.tail {n k : ℕ} {A B : Finset ℕ} {q : ℕ × ℕ} {P : List (ℕ × ℕ)} (h : CS n k A B (q :: P)) :
    CS n k A B P := by
  refine ⟨?_, ?_, fun p hp => h.c_mem p (List.mem_cons_of_mem _ hp), fun p hp => h.d_mem p (List.mem_cons_of_mem _ hp),
    fun p hp => h.notin p (List.mem_cons_of_mem _ hp), fun p hp => h.cntA p (List.mem_cons_of_mem _ hp),
    fun p hp => h.cntB p (List.mem_cons_of_mem _ hp)⟩
  · have h' := h.c_lt
    rw [List.map_cons, List.pairwise_cons] at h'
    exact h'.2
  · have h' := h.d_gt
    rw [List.map_cons, List.pairwise_cons] at h'
    exact h'.2

theorem CS.cons {n k : ℕ} {A B : Finset ℕ} {P : List (ℕ × ℕ)} {c0 d0 : ℕ} (h : CS n k A B P)
    (hc : ∀ p ∈ P, c0 < p.1) (hd : ∀ p ∈ P, p.2 < d0) (hcm : 1 ≤ c0 ∧ c0 + 1 ≤ k) (hdm : k + 1 ≤ d0 ∧ d0 ≤ n)
    (hn : c0 ∉ A ∧ c0 ∉ B ∧ d0 ∉ A ∧ d0 ∉ B) (hA : (A.filter (fun z => inDC c0 d0 z)).card = c0)
    (hB : (B.filter (fun z => inDC c0 d0 z)).card = c0) : CS n k A B ((c0, d0) :: P) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.map_cons, List.pairwise_cons]
    refine ⟨?_, h.c_lt⟩
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    exact hc p hp
  · rw [List.map_cons, List.pairwise_cons]
    refine ⟨?_, h.d_gt⟩
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    exact hd p hp
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hcm
    · exact h.c_mem p hp
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hdm
    · exact h.d_mem p hp
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hn
    · exact h.notin p hp
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hA
    · exact h.cntA p hp
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hB
    · exact h.cntB p hp

theorem pair_move_max {m k : ℕ} {C B : Finset ℕ} (hk : 2 ≤ k) (hp : IsPair m k C B) (h1 : 1 ∉ C) :
    IsPair (m + 1) k (insert (m + 1) (C.erase (C.sup id))) B := by
  obtain ⟨⟨hCr, hCk, hCs, hCw⟩, hBV, hdisj⟩ := hp
  have hCm : ∀ x ∈ C, x ≤ m := fun x hx => (hCr x hx).2
  have hBm : ∀ x ∈ B, x ≤ m := fun x hx => (hBV.1 x hx).2
  have hmC : m + 1 ∉ C := fun h => by have := hCm _ h; omega
  have hne : C.Nonempty := by
    rw [← Finset.card_pos, hCk]
    omega
  obtain ⟨hcC, hle⟩ := sup_facts hne
  have hcm : C.sup id ≤ m := hCm _ hcC
  have hc1 := (hCr _ hcC).1
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hBV.succ, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · omega
    · have := hCr x (Finset.mem_of_mem_erase hx)
      omega
  · rw [Finset.card_insert_of_notMem (fun h => hmC (Finset.mem_of_mem_erase h)), Finset.card_erase_of_mem hcC, hCk]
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
  · rw [Finset.disjoint_insert_left]
    exact ⟨fun h => by have := hBm _ h; omega, Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hdisj⟩

/-- The configuration of the third case of Lemma 9.4: `c = max C`, `b ∈ B` the only element of `C ∪ B` above `c`,
`u` the predecessor of `c` in `C ∪ B`, `1 ∉ C ∪ B`, all `d_i < c`, and a pair with `d_i > u` has `c_i = 1`. -/
structure Case3 (k : ℕ) (C B : Finset ℕ) (P : List (ℕ × ℕ)) (c u b : ℕ) : Prop where
  cC : c ∈ C
  le_c : ∀ x ∈ C, x ≤ c
  bB : b ∈ B
  c_lt_b : c < b
  top : ∀ s ∈ C ∪ B, s ≤ c ∨ s = b
  uS : u ∈ C ∪ B
  u_lt : u < c
  below : ∀ s ∈ C ∪ B, s < c → s ≤ u
  k_le_u : k ≤ u
  one : 1 ∉ C ∪ B
  d_lt : ∀ p ∈ P, p.2 < c
  prof : ∀ p ∈ P, u < p.2 → p.1 = 1
  rk_b : rk (C ∪ B) b = 2 * k
  rk_c : rk (C ∪ B) c + 1 = 2 * k
  rk_u : rk (C ∪ B) u + 2 = 2 * k

theorem case3_setup {m k : ℕ} {C B : Finset ℕ} {P : List (ℕ × ℕ)} (hk : 2 ≤ k)
    (hp : IsPair m k C B) (hcs : CS (m + 1) k C B P)
    (hF : ∀ x ∈ C ∪ B, ∀ y ∈ C ∪ B, F C B P x % 2 = F C B P y % 2) (h1 : 1 ∉ C)
    {b : ℕ} (hbB : b ∈ B) (hbc : C.sup id < b) :
    ∃ u, Case3 k C B P (C.sup id) u b := by
  have hpS' : IsPair (m + 1) k C B := ⟨hp.1.succ, hp.2.1.succ, hp.2.2⟩
  have hcard := hp.card_union
  obtain ⟨⟨hCr, hCk, hCs, hCw⟩, hBV, hdisj⟩ := hp
  set c := C.sup id with hc_def
  have hne : C.Nonempty := by
    rw [← Finset.card_pos, hCk]
    omega
  obtain ⟨hcC, hle⟩ := sup_facts hne
  rw [← hc_def] at hcC hle
  have hpos : ∀ s ∈ C ∪ B, 1 ≤ s := by
    intro s hs
    rcases Finset.mem_union.mp hs with h | h
    · exact (hCr s h).1
    · exact (hBV.1 s h).1
  have hdc : ∀ p ∈ P, p.2 < c := by
    intro p hp
    obtain ⟨a, haC, hda⟩ := (profile hpS' hcs hp).1
    have h2 := (hcs.notin p hp).2.2.1
    have h3 : p.2 ≠ c := fun h => h2 (h ▸ hcC)
    have := hle a haC
    omega
  have hcc : ∀ p ∈ P, p.1 < c := fun p hp => lt_trans (hcs.lt p hp) (hdc p hp)
  have hDall : ∀ z, c ≤ z → cD P z = P.length := fun z hz => cD_all (fun p hp => by have := hdc p hp; omega)
  have hCnone : ∀ z, c ≤ z → cC P z = 0 := fun z hz => cC_none (fun p hp => by have := hcc p hp; omega)
  have hnotC : ∀ z, c < z → ind C z = 0 := by
    intro z hz
    have : z ∉ C := fun h => by have := hle z h; omega
    simp [ind, this]
  -- `b` is the only element above `c`
  have htop : ∀ s ∈ C ∪ B, s ≤ c ∨ s = b := by
    intro s hs
    by_contra hcon
    push Not at hcon
    obtain ⟨hsc, hsb⟩ := hcon
    set T := (C ∪ B).filter (fun z => c < z) with hT_def
    have hbT : b ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hbB, hbc⟩
    have hsT : s ∈ T := Finset.mem_filter.mpr ⟨hs, by omega⟩
    have hTne : T.Nonempty := ⟨b, hbT⟩
    set x := T.min' hTne with hx_def
    have hxT : x ∈ T := Finset.min'_mem T hTne
    have hT2 : (T.erase x).Nonempty := by
      by_cases hbx : b = x
      · exact ⟨s, Finset.mem_erase.mpr ⟨fun h => hsb (h.trans hbx.symm), hsT⟩⟩
      · exact ⟨b, Finset.mem_erase.mpr ⟨hbx, hbT⟩⟩
    set y := (T.erase x).min' hT2 with hy_def
    have hyT : y ∈ T.erase x := Finset.min'_mem _ hT2
    have hyx : y ≠ x := (Finset.mem_erase.mp hyT).1
    have hyT' : y ∈ T := Finset.mem_of_mem_erase hyT
    have hxy : x ≤ y := Finset.min'_le T y hyT'
    have hxlt : x < y := lt_of_le_of_ne hxy (Ne.symm hyx)
    rw [hT_def, Finset.mem_filter] at hxT hyT'
    have hno : ∀ s' ∈ C ∪ B, ¬ (x < s' ∧ s' < y) := by
      rintro s' hs' ⟨h1', h2'⟩
      have hs'T : s' ∈ T.erase x :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr ⟨hs', by omega⟩⟩
      have : y ≤ s' := Finset.min'_le _ s' hs'T
      omega
    have hrk := rk_gap_lt hyT'.1 hxlt hno
    have hFx := hF x hxT.1 y hyT'.1
    unfold F at hFx
    rw [hnotC x hxT.2, hnotC y hyT'.2, hDall x (by omega), hDall y (by omega), hCnone x (by omega),
      hCnone y (by omega), hrk] at hFx
    omega
  have hSle : ∀ s ∈ C ∪ B, s ≤ b := by
    intro s hs
    rcases htop s hs with h | h
    · omega
    · omega
  have hbS : b ∈ C ∪ B := Finset.mem_union_right _ hbB
  have hrb : rk (C ∪ B) b = 2 * k := by rw [rk_max hSle, hcard]
  have hrc : rk (C ∪ B) c + 1 = 2 * k := by
    rw [← rk_erase_of_lt (a := b) hbc, rk_max, Finset.card_erase_add_one hbS, hcard]
    intro s hs
    rcases htop s (Finset.mem_of_mem_erase hs) with h | h
    · exact h
    · exact absurd h (Finset.mem_erase.mp hs).1
  -- `1 ∉ C ∪ B`
  have hone : 1 ∉ C ∪ B := by
    intro h1S
    have h1B : 1 ∈ B := by
      rcases Finset.mem_union.mp h1S with h | h
      · exact absurd h h1
      · exact h
    have hr1 : rk (C ∪ B) 1 = 1 := rk_min h1S hpos
    have hFb := hF b hbS 1 h1S
    unfold F at hFb
    have hD1 : cD P 1 = 0 := cD_none (fun p hp => by have := hcs.d_mem p hp; omega)
    have hC1 : cC P 1 = P.length := cC_all (fun p hp => (hcs.c_mem p hp).1)
    have hi1 : ind C 1 = 0 := by simp [ind, h1]
    rw [hnotC b hbc, hDall b (by omega), hCnone b (by omega), hrb, hD1, hC1, hi1, hr1] at hFb
    omega
  -- the predecessor `u` of `c`
  have hT'ne : ((C ∪ B).filter (fun s => s < c)).Nonempty := by
    have hk1 : (C.erase c).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hcC, hCk]
      omega
    obtain ⟨a, ha⟩ := hk1
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_of_mem_erase ha),
      lt_of_le_of_ne (hle a (Finset.mem_of_mem_erase ha)) (Finset.mem_erase.mp ha).1⟩⟩
  set u := ((C ∪ B).filter (fun s => s < c)).max' hT'ne with hu_def
  have huT : u ∈ (C ∪ B).filter (fun s => s < c) := Finset.max'_mem _ hT'ne
  rw [Finset.mem_filter] at huT
  have hbelow : ∀ s ∈ C ∪ B, s < c → s ≤ u := fun s hs hsc =>
    Finset.le_max' _ s (Finset.mem_filter.mpr ⟨hs, hsc⟩)
  have hku : k ≤ u := by
    have hsub : C.erase c ⊆ Finset.Icc 2 u := by
      intro a ha
      have haC := Finset.mem_of_mem_erase ha
      have hac := (Finset.mem_erase.mp ha).1
      have ha1 : a ≠ 1 := fun h => h1 (h ▸ haC)
      have h2 := (hCr a haC).1
      have h3 := hbelow a (Finset.mem_union_left _ haC) (lt_of_le_of_ne (hle a haC) hac)
      rw [Finset.mem_Icc]
      omega
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hcC, hCk, Nat.card_Icc] at this
    omega
  have hru : rk (C ∪ B) u + 2 = 2 * k := by
    have hno : ∀ s ∈ C ∪ B, ¬ (u < s ∧ s < c) := by
      rintro s hs ⟨h1', h2'⟩
      have := hbelow s hs h2'
      omega
    have := rk_gap_lt (Finset.mem_union_left _ hcC) huT.2 hno
    omega
  -- a pair with `d_i > u` has `c_i = 1` (Lemma 9.2)
  have hprof : ∀ p ∈ P, u < p.2 → p.1 = 1 := by
    intro p hp hup
    have hdp := hdc p hp
    have hA : (C.filter (fun z => p.2 ≤ z)) = {c} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hz, hpz⟩
        by_contra hzc
        have := hbelow z (Finset.mem_union_left _ hz) (lt_of_le_of_ne (hle z hz) hzc)
        omega
      · rintro rfl
        exact ⟨hcC, le_of_lt hdp⟩
    have hB : (B.filter (fun z => p.2 ≤ z)) = {b} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hz, hpz⟩
        rcases htop z (Finset.mem_union_right _ hz) with h | h
        · rcases Nat.lt_or_ge z c with h' | h'
          · have := hbelow z (Finset.mem_union_right _ hz) h'
            omega
          · have hzc : z = c := by omega
            exact absurd (hzc ▸ hz) (Finset.disjoint_left.mp hdisj hcC)
        · exact h
      · rintro rfl
        exact ⟨hbB, by omega⟩
    exact ((profile hpS' hcs hp).2.2 (by rw [hA, Finset.card_singleton]) (by rw [hB, Finset.card_singleton]))
  exact ⟨u, ⟨hcC, hle, hbB, hbc, htop, huT.1, huT.2, hbelow, hku, hone, hdc, hprof, hrb, hrc, hru⟩⟩

end SGCrit.QGXG
