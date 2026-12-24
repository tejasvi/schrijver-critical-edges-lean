import SGCrit.QGXG.Rec

/-!
# Section 9: from almost-interlacing pairs back to smaller cycles

Let `(A, B)` be an almost-interlacing pair in `C_n`.

* `almostInter_pred`: if `A` and `B` are vertices of `SG(n-1,k)`, then `(A, B)` is almost-interlacing in `C_{n-1}` (the
  converse of Lemma 9.3).
* `top_mem`: if `A` contains `1` and `n - 1`, then `n ∈ B`. So if neither set contains `n`, both are vertices of
  `SG(n-1,k)`.
* `clone_inv`: if `n ∈ A` and `n - 1 ∉ B`, then `n - 2 ∉ A`, and `(C, B)` with `C = (A ∖ {n}) ∪ {n - 1}` is
  almost-interlacing in `C_{n-1}`, with the same alternator; moreover `cl(C, n) = A`.
* `fill_inv`: if `n ∈ A` and `n - 1 ∈ B`, remove `n` from `A`, and from `B` the element `1` if `1 ∈ B` and `n - 1`
  otherwise, and subtract `1` from all elements. This gives an almost-interlacing pair in `C_{n-2}`: the alternator is
  shifted in the same way, after removal of the pair with `c = 1` if there is one. The original sets are the images
  under `g_n` and `g'`.

These are the converses of the closure lemmas (Lemmas 9.3, 9.4 and 9.7) that are needed to show that every
almost-interlacing pair is obtained by the recursion of Kaiser and Stehlík (`SGCrit.QGXG.xg_sub_qg`). They are Lemma 9.10 of
version 6 of the note.
-/

namespace SGCrit.QGXG

/-- The converse of Lemma 9.3. -/
theorem almostInter_pred {m k : ℕ} {A B : Finset ℕ} (hA : IsV m k A) (hB : IsV m k B)
    (h : AlmostInter (m + 1) k A B) : AlmostInter m k A B := by
  obtain ⟨hp, P, hcs, halt⟩ := h
  refine ⟨⟨hA, hB, hp.2.2⟩, P, ⟨hcs.c_lt, hcs.d_gt, hcs.c_mem, fun p hpP => ⟨(hcs.d_mem p hpP).1, ?_⟩, hcs.notin,
    hcs.cntA, hcs.cntB⟩, halt⟩
  obtain ⟨⟨a, ha, hda⟩, -, -⟩ := profile hp hcs hpP
  exact hda.trans (hA.1 a ha).2

/-- If `1` and `n - 1` lie in `A`, then `n` lies in `B` (`n = m + 1`). -/
theorem top_mem {m k : ℕ} (hk : 1 ≤ k) (hm : 2 * k ≤ m) {A B : Finset ℕ} (h : AlmostInter (m + 1) k A B)
    (h1 : 1 ∈ A) (hmA : m ∈ A) : m + 1 ∈ B := by
  by_contra hB
  obtain ⟨hp, P, hcs, halt⟩ := h
  have hF := (altOK_iff_F hp hcs).mp halt
  have hcard := hp.card_union
  have hAm : ∀ x ∈ A, x ≤ m := by
    intro x hx
    have h2 := (hp.1.1 x hx).2
    have h3 : x ≠ m + 1 := fun e => hp.1.2.2.1 m hmA (e ▸ hx)
    omega
  have hSm : ∀ s ∈ A ∪ B, 1 ≤ s ∧ s ≤ m := by
    intro s hs
    rcases Finset.mem_union.mp hs with h2 | h2
    · exact ⟨(hp.1.1 s h2).1, hAm s h2⟩
    · have h3 := hp.2.1.1 s h2
      have h4 : s ≠ m + 1 := fun e => hB (e ▸ h2)
      omega
  have hdm : ∀ p ∈ P, p.2 ≤ m := by
    intro p hpP
    obtain ⟨⟨a, ha, hda⟩, -, -⟩ := profile hp hcs hpP
    exact hda.trans (hAm a ha)
  have h1S : 1 ∈ A ∪ B := Finset.mem_union_left _ h1
  have hmS : m ∈ A ∪ B := Finset.mem_union_left _ hmA
  have e := hF 1 h1S m hmS
  unfold F at e
  rw [cD_none (fun p hpP => by have := hcs.d_mem p hpP; omega), cC_all (fun p hpP => (hcs.c_mem p hpP).1),
    rk_min h1S (fun s hs => (hSm s hs).1), cD_all hdm, cC_none (fun p hpP => by have := hcs.c_mem p hpP; omega),
    rk_max (fun s hs => (hSm s hs).2), hcard] at e
  have i1 : ind A 1 = 1 := by simp [ind, h1]
  have i2 : ind A m = 1 := by simp [ind, hmA]
  rw [i1, i2] at e
  omega

/-- If `n ∈ A` and `n - 1 ∉ B`, then `(A, B) = (cl(C, n), B)` for the almost-interlacing pair `(C, B)` of `C_{n-1}`
with `C = (A ∖ {n}) ∪ {n - 1}` (`n = m + 1`). -/
theorem clone_inv {m k : ℕ} (hk : 1 ≤ k) (hm : 2 * k ≤ m) {A B : Finset ℕ} (h : AlmostInter (m + 1) k A B)
    (hnA : m + 1 ∈ A) (hmB : m ∉ B) :
    AlmostInter m k (insert m (A.erase (m + 1))) B ∧ cl (insert m (A.erase (m + 1))) (m + 1) = A := by
  obtain ⟨hp, P, hcs, halt⟩ := h
  have hF := (altOK_iff_F hp hcs).mp halt
  have hcard := hp.card_union
  have hp' := hp
  obtain ⟨⟨hAr, hAk, hAs, hAw⟩, ⟨hBr, hBk, hBs, hBw⟩, hdj⟩ := hp'
  have h1A : 1 ∉ A := fun h1 => hAw ⟨hnA, h1⟩
  have hnB : m + 1 ∉ B := Finset.disjoint_left.mp hdj hnA
  have hmA : m ∉ A := fun h1 => hAs m h1 hnA
  have hBm : ∀ x ∈ B, x + 1 ≤ m := by
    intro x hx
    have h1 := (hBr x hx).2
    have h2 : x ≠ m + 1 := fun e => hnB (e ▸ hx)
    have h3 : x ≠ m := fun e => hmB (e ▸ hx)
    omega
  have hdm : ∀ p ∈ P, p.2 + 1 ≤ m := by
    intro p hpP
    obtain ⟨-, ⟨b, hb, hdb⟩, -⟩ := profile hp hcs hpP
    have := hBm b hb
    omega
  have hcm : ∀ p ∈ P, p.1 + 2 ≤ m := fun p hpP => by
    have := hcs.c_mem p hpP
    omega
  have hSr : ∀ s ∈ A ∪ B, 1 ≤ s ∧ s ≤ m + 1 := by
    intro s hs
    rcases Finset.mem_union.mp hs with h2 | h2
    · exact hAr s h2
    · exact hBr s h2
  have hmS : m ∉ A ∪ B := fun h1 => (Finset.mem_union.mp h1).elim hmA hmB
  have hnS : m + 1 ∈ A ∪ B := Finset.mem_union_left _ hnA
  have iA : ind A (m + 1) = 1 := by simp [ind, hnA]
  -- `n - 2 ∉ A`
  have hm1A : m - 1 ∉ A := by
    intro h1
    have h1S : m - 1 ∈ A ∪ B := Finset.mem_union_left _ h1
    have e := hF (m - 1) h1S (m + 1) hnS
    have hrk : rk (A ∪ B) (m + 1) = rk (A ∪ B) (m - 1) + 1 := by
      refine rk_gap_lt hnS (by omega) ?_
      rintro s hs ⟨h2, h3⟩
      exact hmS (by rwa [show m = s by omega])
    unfold F at e
    rw [cD_all (fun p hpP => by have := hdm p hpP; omega), cC_none (fun p hpP => by have := hcm p hpP; omega),
      cD_all (fun p hpP => by have := hdm p hpP; omega), cC_none (fun p hpP => by have := hcm p hpP; omega), hrk,
      iA] at e
    have i1 : ind A (m - 1) = 1 := by simp [ind, h1]
    rw [i1] at e
    omega
  have hme : m ∉ A.erase (m + 1) := fun h1 => hmA (Finset.mem_of_mem_erase h1)
  have hCV : IsV m k (insert m (A.erase (m + 1))) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · omega
      · have h1 := hAr x (Finset.mem_of_mem_erase hx)
        have h2 := (Finset.mem_erase.mp hx).1
        omega
    · rw [Finset.card_insert_of_notMem hme, Finset.card_erase_of_mem hnA, hAk]
      omega
    · intro x hx hx1
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rcases Finset.mem_insert.mp hx1 with h1 | h1
        · omega
        · exact (Finset.mem_erase.mp h1).1 rfl
      · rcases Finset.mem_insert.mp hx1 with h1 | h1
        · exact hm1A (by rw [show m - 1 = x by omega]; exact Finset.mem_of_mem_erase hx)
        · exact hAs x (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase h1)
    · rintro ⟨-, h1⟩
      rcases Finset.mem_insert.mp h1 with h2 | h2
      · omega
      · exact h1A (Finset.mem_of_mem_erase h2)
  have hBV : IsV m k B :=
    ⟨fun x hx => ⟨(hBr x hx).1, by have := hBm x hx; omega⟩, hBk, hBs, fun h1 => hmB h1.1⟩
  have hpair : IsPair m k (insert m (A.erase (m + 1))) B := by
    refine ⟨hCV, hBV, ?_⟩
    rw [Finset.disjoint_insert_left]
    exact ⟨hmB, Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hdj⟩
  have hcs' : CS m k (insert m (A.erase (m + 1))) B P := by
    refine ⟨hcs.c_lt, hcs.d_gt, hcs.c_mem, fun p hpP => ⟨(hcs.d_mem p hpP).1, by have := hdm p hpP; omega⟩, ?_, ?_,
      hcs.cntB⟩
    · intro p hpP
      obtain ⟨n1, n2, n3, n4⟩ := hcs.notin p hpP
      have h1 := hdm p hpP
      have h2 := hcm p hpP
      refine ⟨?_, n2, ?_, n4⟩
      · rw [Finset.mem_insert]
        rintro (h3 | h3)
        · omega
        · exact n1 (Finset.mem_of_mem_erase h3)
      · rw [Finset.mem_insert]
        rintro (h3 | h3)
        · omega
        · exact n3 (Finset.mem_of_mem_erase h3)
    · intro p hpP
      have h1 := hdm p hpP
      have hI : inDC p.1 p.2 m := Or.inl (by omega)
      have hnF : m + 1 ∈ A.filter (fun z => inDC p.1 p.2 z) := Finset.mem_filter.mpr ⟨hnA, Or.inl (by omega)⟩
      have hnot : m ∉ (A.filter (fun z => inDC p.1 p.2 z)).erase (m + 1) := fun h2 =>
        hmA (Finset.mem_filter.mp (Finset.mem_of_mem_erase h2)).1
      rw [Finset.filter_insert, ite_eq_left hI, Finset.filter_erase, Finset.card_insert_of_notMem hnot,
        Finset.card_erase_add_one hnF]
      exact hcs.cntA p hpP
  have hS := union_move (C := A) (B := B) (a := m + 1) (m := m) hnB
  have hSm : ∀ s ∈ insert m (A.erase (m + 1)) ∪ B, s ≤ m := by
    intro s hs
    rcases Finset.mem_union.mp hs with h1 | h1
    · exact (hCV.1 s h1).2
    · have := hBm s h1
      omega
  refine ⟨⟨hpair, P, hcs', (altOK_iff_F hpair hcs').mpr ?_⟩, ?_⟩
  · apply const_transfer (swapTo m (m + 1)) 0 _ _ hF
    · intro x hx
      by_cases hxm : x = m
      · rw [hxm, swapTo_eq]
        exact hnS
      · rw [swapTo_ne hxm]
        rw [hS] at hx
        rcases Finset.mem_insert.mp hx with h1 | h1
        · exact absurd h1 hxm
        · exact Finset.mem_of_mem_erase h1
    · intro x hx
      by_cases hxm : x = m
      · rw [hxm, swapTo_eq]
        unfold F
        rw [ind_move_top, iA, cD_all (fun p hpP => by have := hdm p hpP; omega),
          cD_all (fun p hpP => by have := hdm p hpP; omega), cC_none (fun p hpP => by have := hcm p hpP; omega),
          cC_none (fun p hpP => by have := hcm p hpP; omega), rk_max hSm, hpair.card_union,
          rk_max (fun s hs => (hSr s hs).2), hcard]
        rfl
      · rw [swapTo_ne hxm]
        have hx1 : x ≠ m + 1 := fun e => by have := hSm x hx; omega
        have hx2 : x < m := by have := hSm x hx; omega
        unfold F
        rw [ind_move hxm hx1, hS, rk_insert_of_lt hx2, rk_erase_of_lt (by omega)]
        rfl
  · have h1C : 1 ∉ insert m (A.erase (m + 1)) := by
      rw [Finset.mem_insert]
      rintro (h1 | h1)
      · omega
      · exact h1A (Finset.mem_of_mem_erase h1)
    have hsup : (insert m (A.erase (m + 1))).sup id = m :=
      le_antisymm (Finset.sup_le (fun x hx => (hCV.1 x hx).2))
        (Finset.le_sup (f := id) (Finset.mem_insert_self m _))
    unfold cl core
    rw [ite_eq_right h1C, hsup, Finset.erase_insert hme, Finset.insert_erase hnA]

/-! ### Level `n - 2` -/

/-- `Y - 1 = {y - 1 : y ∈ Y}`. -/
def down (Y : Finset ℕ) : Finset ℕ := Y.image (· - 1)

theorem shift_down {Y : Finset ℕ} (h : ∀ y ∈ Y, 1 ≤ y) : shift (down Y) = Y := by
  ext z
  rw [mem_shift]
  unfold down
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have := h x hx
    rwa [show x - 1 + 1 = x by omega]
  · intro hz
    exact ⟨z - 1, Finset.mem_image.mpr ⟨z, hz, rfl⟩, by have := h z hz; omega⟩

theorem shiftP_down {L : List (ℕ × ℕ)} (h : ∀ p ∈ L, 1 ≤ p.1 ∧ 1 ≤ p.2) :
    shiftP (L.map (fun p => (p.1 - 1, p.2 - 1))) = L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    have h1 := h p (List.mem_cons.mpr (Or.inl rfl))
    have h2 := ih (fun q hq => h q (List.mem_cons.mpr (Or.inr hq)))
    unfold shiftP at h2 ⊢
    rw [List.map_cons, List.map_cons, h2]
    congr 1
    exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)

theorem filter_shift (Y : Finset ℕ) (q : ℕ × ℕ) : (shift Y).filter (fun z => inDC (q.1 + 1) (q.2 + 1) z) =
    shift (Y.filter (fun z => inDC q.1 q.2 z)) := by
  ext w
  rw [Finset.mem_filter, mem_shift, mem_shift]
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hI⟩
    refine ⟨z, Finset.mem_filter.mpr ⟨hz, ?_⟩, rfl⟩
    have hI' : q.2 + 1 ≤ z + 1 ∨ z + 1 ≤ q.1 + 1 := hI
    show q.2 ≤ z ∨ z ≤ q.1
    omega
  · rintro ⟨z, hz, rfl⟩
    have hz' := Finset.mem_filter.mp hz
    refine ⟨⟨z, hz'.1, rfl⟩, ?_⟩
    have hI : q.2 ≤ z ∨ z ≤ q.1 := hz'.2
    show q.2 + 1 ≤ z + 1 ∨ z + 1 ≤ q.1 + 1
    omega

/-- The converse of `cs_shift`: a control system for `((Q + 1) ∪ {x}, (P + 1) ∪ {y})` whose pairs all have `c ≥ 2` and
whose intervals contain `x` and `y` is a shifted control system for `(Q, P)`. -/
theorem cs_unshift {m k : ℕ} {P Q : Finset ℕ} {L : List (ℕ × ℕ)} {x y : ℕ}
    (hcs : CS (m + 2) k (insert x (shift Q)) (insert y (shift P)) (shiftP L)) (hc : ∀ q ∈ L, 1 ≤ q.1)
    (hd : ∀ q ∈ L, q.2 ≤ m) (hxI : ∀ q ∈ L, inDC (q.1 + 1) (q.2 + 1) x) (hyI : ∀ q ∈ L, inDC (q.1 + 1) (q.2 + 1) y)
    (hxQ : x ∉ shift Q) (hyP : y ∉ shift P) : CS m (k - 1) Q P L := by
  have hm : ∀ q ∈ L, ((q.1 + 1, q.2 + 1) : ℕ × ℕ) ∈ shiftP L := fun q hq => mem_shiftP.mpr ⟨q, hq, rfl⟩
  have hcnt : ∀ (Y : Finset ℕ) (w : ℕ) (q : ℕ × ℕ), w ∉ shift Y → inDC (q.1 + 1) (q.2 + 1) w →
      ((insert w (shift Y)).filter (fun z => inDC (q.1 + 1) (q.2 + 1) z)).card =
        (Y.filter (fun z => inDC q.1 q.2 z)).card + 1 := by
    intro Y w q hw hI
    rw [Finset.filter_insert, ite_eq_left hI, Finset.card_insert_of_notMem (fun h => hw (Finset.mem_filter.mp h).1),
      filter_shift, card_shift]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hcs.c_lt
    rw [show (shiftP L).map Prod.fst = (L.map Prod.fst).map (· + 1) by simp [shiftP, Function.comp_def]] at h
    exact (List.pairwise_map.mp h).imp (fun hab => by omega)
  · have h := hcs.d_gt
    rw [show (shiftP L).map Prod.snd = (L.map Prod.snd).map (· + 1) by simp [shiftP, Function.comp_def]] at h
    exact (List.pairwise_map.mp h).imp (fun hab => by omega)
  · intro q hq
    have h1 := (hcs.c_mem _ (hm q hq)).2
    have h2 := hc q hq
    dsimp only at h1
    omega
  · intro q hq
    have h1 := (hcs.d_mem _ (hm q hq)).1
    have h2 := hc q hq
    have h3 := (hcs.c_mem _ (hm q hq)).2
    have h4 := hd q hq
    dsimp only at h1 h3
    omega
  · intro q hq
    obtain ⟨n1, n2, n3, n4⟩ := hcs.notin _ (hm q hq)
    dsimp only at n1 n2 n3 n4
    exact ⟨fun h => n1 (Finset.mem_insert_of_mem (succ_mem_shift.mpr h)),
      fun h => n2 (Finset.mem_insert_of_mem (succ_mem_shift.mpr h)),
      fun h => n3 (Finset.mem_insert_of_mem (succ_mem_shift.mpr h)),
      fun h => n4 (Finset.mem_insert_of_mem (succ_mem_shift.mpr h))⟩
  · intro q hq
    have h1 := hcs.cntA _ (hm q hq)
    dsimp only at h1
    rw [hcnt Q x q hxQ (hxI q hq)] at h1
    omega
  · intro q hq
    have h1 := hcs.cntB _ (hm q hq)
    dsimp only at h1
    rw [hcnt P y q hyP (hyI q hq)] at h1
    omega

/-- The pair `(P, Q)` of `C_m` is almost-interlacing if `((Q + 1) ∪ {m + 2}, (P + 1) ∪ {y})`, `y ∈ {1, m + 1}`, is
almost-interlacing in `C_{m+2}` and its second set contains `m + 1`. -/
theorem fill_core {m k : ℕ} (hk : 2 ≤ k) {P Q : Finset ℕ} {y : ℕ} (hy : y = 1 ∨ y = m + 1)
    (hpair : IsPair m (k - 1) P Q) (hyP : y ∉ shift P)
    (h : AlmostInter (m + 2) k (insert (m + 2) (shift Q)) (insert y (shift P))) (hmB : m + 1 ∈ insert y (shift P)) :
    AlmostInter m (k - 1) P Q := by
  obtain ⟨hp, R, hcs, halt⟩ := h
  have hF := (altOK_iff_F hp hcs).mp halt
  have hPr : ∀ z ∈ P, 1 ≤ z ∧ z ≤ m := hpair.1.1
  have hQr : ∀ z ∈ Q, 1 ≤ z ∧ z ≤ m := hpair.2.1.1
  have hdj := hp.2.2
  have hxQ : m + 2 ∉ shift Q := fun h1 => by
    have := shift_le (fun z hz => (hQr z hz).2) h1
    omega
  have hxP : m + 2 ∉ shift P := fun h1 => by
    have := shift_le (fun z hz => (hPr z hz).2) h1
    omega
  have hyQ : y ∉ shift Q := fun h1 =>
    Finset.disjoint_left.mp hdj (Finset.mem_insert_of_mem h1) (Finset.mem_insert_self y _)
  have hxy : m + 2 ≠ y := by omega
  have hnA : m + 2 ∈ insert (m + 2) (shift Q) := Finset.mem_insert_self _ _
  -- all `d` are at most `m`
  have hdm : ∀ p ∈ R, p.2 ≤ m := by
    intro p hpR
    obtain ⟨-, -, n3, n4⟩ := hcs.notin p hpR
    have h1 := (hcs.d_mem p hpR).2
    have h2 : p.2 ≠ m + 2 := fun e => n3 (e ▸ hnA)
    have h3 : p.2 ≠ m + 1 := fun e => n4 (e ▸ hmB)
    omega
  -- remove the pair with `c = 1`
  obtain ⟨L, hL2, hLm, hLcs, hLF⟩ : ∃ L : List (ℕ × ℕ), (∀ p ∈ L, 2 ≤ p.1) ∧ (∀ p ∈ L, p.2 ≤ m) ∧
      CS (m + 2) k (insert (m + 2) (shift Q)) (insert y (shift P)) L ∧
      ∀ z ∈ Q ∪ P, ∀ w ∈ Q ∪ P, F (insert (m + 2) (shift Q)) (insert y (shift P)) L (z + 1) % 2 =
        F (insert (m + 2) (shift Q)) (insert y (shift P)) L (w + 1) % 2 := by
    have hmemS : ∀ z ∈ Q ∪ P, z + 1 ∈ insert (m + 2) (shift Q) ∪ insert y (shift P) := by
      intro z hz
      rcases Finset.mem_union.mp hz with h1 | h1
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (succ_mem_shift.mpr h1))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (succ_mem_shift.mpr h1))
    by_cases hall : ∀ p ∈ R, 2 ≤ p.1
    · exact ⟨R, hall, hdm, hcs, fun z hz w hw => hF _ (hmemS z hz) _ (hmemS w hw)⟩
    · -- the first pair is `(1, d)`
      obtain ⟨p0, T, rfl⟩ : ∃ p0 T, R = p0 :: T := by
        cases R with
        | nil => exact absurd (fun p hpR => absurd hpR (List.not_mem_nil)) hall
        | cons p0 T => exact ⟨p0, T, rfl⟩
      have hlt0 := hcs.c_lt
      rw [List.map_cons] at hlt0
      have hlt := List.pairwise_cons.mp hlt0
      have h0 := hcs.c_mem p0 (List.mem_cons.mpr (Or.inl rfl))
      have hT2 : ∀ p ∈ T, p0.1 < p.1 := fun p hpT => hlt.1 p.1 (List.mem_map.mpr ⟨p, hpT, rfl⟩)
      have h01 : p0.1 = 1 := by
        by_contra hne
        apply hall
        intro p hpR
        rcases List.mem_cons.mp hpR with rfl | hpT
        · omega
        · have := hT2 p hpT
          omega
      have hTR : ∀ p ∈ T, p ∈ p0 :: T := fun p hpT => List.mem_cons.mpr (Or.inr hpT)
      have hy1 : y = m + 1 := by
        rcases hy with h1 | h1
        · obtain ⟨-, n2, -, -⟩ := hcs.notin p0 (List.mem_cons.mpr (Or.inl rfl))
          exact absurd (by rw [h01, ← h1]; exact Finset.mem_insert_self y _) n2
        · exact h1
      have hd0 := hdm p0 (List.mem_cons.mpr (Or.inl rfl))
      have hcA := hcs.cntA p0 (List.mem_cons.mpr (Or.inl rfl))
      have hcB := hcs.cntB p0 (List.mem_cons.mpr (Or.inl rfl))
      rw [h01] at hcA hcB
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcA
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcB
      have ha1 : m + 2 = a := Finset.mem_singleton.mp (ha ▸ Finset.mem_filter.mpr ⟨hnA, Or.inl (by omega)⟩)
      have hb1 : m + 1 = b := Finset.mem_singleton.mp (hb ▸ Finset.mem_filter.mpr ⟨hmB, Or.inl (by omega)⟩)
      -- the other elements lie below `d`
      have hlow : ∀ z ∈ Q ∪ P, z + 1 < p0.2 := by
        intro z hz
        by_contra hge
        rcases Finset.mem_union.mp hz with h1 | h1
        · have h2 : z + 1 = a := Finset.mem_singleton.mp (ha ▸ Finset.mem_filter.mpr
            ⟨Finset.mem_insert_of_mem (succ_mem_shift.mpr h1), Or.inl (by omega)⟩)
          have := (hQr z h1).2
          omega
        · have h2 : z + 1 = b := Finset.mem_singleton.mp (hb ▸ Finset.mem_filter.mpr
            ⟨Finset.mem_insert_of_mem (succ_mem_shift.mpr h1), Or.inl (by omega)⟩)
          exact hyP (by rw [hy1, hb1, ← h2]; exact succ_mem_shift.mpr h1)
      have hone : ∀ z ∈ Q ∪ P, 1 ≤ z := by
        intro z hz
        rcases Finset.mem_union.mp hz with h1 | h1
        · exact (hQr z h1).1
        · exact (hPr z h1).1
      have hdrop : ∀ z ∈ Q ∪ P, F (insert (m + 2) (shift Q)) (insert y (shift P)) (p0 :: T) (z + 1) =
          F (insert (m + 2) (shift Q)) (insert y (shift P)) T (z + 1) := by
        intro z hz
        have h1 := hlow z hz
        have h2 := hone z hz
        obtain ⟨c0, d0⟩ := p0
        dsimp only at h01 h1
        rw [F_cons, ite_eq_right (by omega), ite_eq_right (by omega)]
        rfl
      refine ⟨T, fun p hpT => by have := hT2 p hpT; omega, fun p hpT => hdm p (hTR p hpT),
        ⟨?_, ?_, fun p hpT => hcs.c_mem p (hTR p hpT), fun p hpT => hcs.d_mem p (hTR p hpT),
          fun p hpT => hcs.notin p (hTR p hpT), fun p hpT => hcs.cntA p (hTR p hpT),
          fun p hpT => hcs.cntB p (hTR p hpT)⟩, ?_⟩
      · have h1 := hcs.c_lt
        rw [List.map_cons] at h1
        exact (List.pairwise_cons.mp h1).2
      · have h1 := hcs.d_gt
        rw [List.map_cons] at h1
        exact (List.pairwise_cons.mp h1).2
      · intro z hz w hw
        rw [← hdrop z hz, ← hdrop w hw]
        exact hF _ (hmemS z hz) _ (hmemS w hw)
  -- shift by one
  obtain ⟨L', rfl⟩ : ∃ L', L = shiftP L' := ⟨_, (shiftP_down (fun p hpL => by
    have h1 := hL2 p hpL
    have h2 := (hLcs.d_mem p hpL).1
    omega)).symm⟩
  have hm' : ∀ q ∈ L', ((q.1 + 1, q.2 + 1) : ℕ × ℕ) ∈ shiftP L' := fun q hq => mem_shiftP.mpr ⟨q, hq, rfl⟩
  have hcs2 : CS m (k - 1) Q P L' := by
    refine cs_unshift hLcs (fun q hq => ?_) (fun q hq => ?_) (fun q hq => ?_) (fun q hq => ?_) hxQ hyP
    · have := hL2 _ (hm' q hq)
      dsimp only at this
      omega
    · have := hLm _ (hm' q hq)
      dsimp only at this
      omega
    · have := hLm _ (hm' q hq)
      dsimp only at this
      exact Or.inl (by omega)
    · have := hLm _ (hm' q hq)
      dsimp only at this
      rcases hy with h1 | h1
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
  have hyS : y ∉ shift (Q ∪ P) := by
    rw [shift_union, Finset.mem_union]
    rintro (h1 | h1)
    · exact hyQ h1
    · exact hyP h1
  have hxS : m + 2 ∉ shift (Q ∪ P) := by
    rw [shift_union, Finset.mem_union]
    rintro (h1 | h1)
    · exact hxQ h1
    · exact hxP h1
  have hzm : ∀ z ∈ Q ∪ P, z ≤ m := by
    intro z hz
    rcases Finset.mem_union.mp hz with h1 | h1
    · exact (hQr z h1).2
    · exact (hPr z h1).2
  apply almostInter_symm
  refine ⟨hpair.symm, L', hcs2, (altOK_iff_F hpair.symm hcs2).mpr ?_⟩
  intro z hz w hw
  have e := hLF z hz w hw
  rw [F_shift hxy (Or.inr (Or.inr rfl)) (by omega) hxS hyS hz (hzm z hz),
    F_shift hxy (Or.inr (Or.inr rfl)) (by omega) hxS hyS hw (hzm w hw)] at e
  omega

/-- If `n ∈ A`, `n - 1 ∈ B` and `1 ∉ B`, then `A` does not contain both `2` and `n - 2` (`n = m + 2`). -/
theorem not_two {m k : ℕ} (hk : 2 ≤ k) (hm : 2 * k ≤ m) {A B : Finset ℕ} (h : AlmostInter (m + 2) k A B)
    (hnA : m + 2 ∈ A) (hmB : m + 1 ∈ B) (h1B : 1 ∉ B) (hmA : m ∈ A) : 2 ∉ A := by
  intro h2A
  obtain ⟨hp, P, hcs, halt⟩ := h
  have hF := (altOK_iff_F hp hcs).mp halt
  have hcard := hp.card_union
  have h1A : 1 ∉ A := fun h1 => hp.1.2.2.2 ⟨hnA, h1⟩
  have hSr : ∀ s ∈ A ∪ B, 2 ≤ s ∧ s ≤ m + 2 := by
    intro s hs
    rcases Finset.mem_union.mp hs with h1 | h1
    · have h2 := hp.1.1 s h1
      have h3 : s ≠ 1 := fun e => h1A (e ▸ h1)
      omega
    · have h2 := hp.2.1.1 s h1
      have h3 : s ≠ 1 := fun e => h1B (e ▸ h1)
      omega
  have hc2 : ∀ p ∈ P, 2 ≤ p.1 := by
    intro p hpP
    by_contra hc
    have h1 := (hcs.c_mem p hpP).1
    have h01 : p.1 = 1 := by omega
    obtain ⟨-, -, n3, n4⟩ := hcs.notin p hpP
    have h2 := (hcs.d_mem p hpP).2
    have h3 : p.2 ≠ m + 2 := fun e => n3 (e ▸ hnA)
    have h4 : p.2 ≠ m + 1 := fun e => n4 (e ▸ hmB)
    have hcA := hcs.cntA p hpP
    rw [h01] at hcA
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcA
    have ha1 : m + 2 = a := Finset.mem_singleton.mp (ha ▸ Finset.mem_filter.mpr ⟨hnA, Or.inl (by omega)⟩)
    have ha2 : m = a := Finset.mem_singleton.mp (ha ▸ Finset.mem_filter.mpr ⟨hmA, Or.inl (by omega)⟩)
    omega
  have h2S : 2 ∈ A ∪ B := Finset.mem_union_left _ h2A
  have hnS : m + 2 ∈ A ∪ B := Finset.mem_union_left _ hnA
  have e := hF 2 h2S (m + 2) hnS
  unfold F at e
  rw [cD_none (fun p hpP => by have := hcs.d_mem p hpP; omega), cC_all hc2, rk_min h2S (fun s hs => (hSr s hs).1),
    cD_all (fun p hpP => (hcs.d_mem p hpP).2), cC_none (fun p hpP => by have := hcs.c_mem p hpP; omega),
    rk_max (fun s hs => (hSr s hs).2), hcard] at e
  have i1 : ind A 2 = 1 := by simp [ind, h2A]
  have i2 : ind A (m + 2) = 1 := by simp [ind, hnA]
  rw [i1, i2] at e
  omega

/-- If `n ∈ A` and `n - 1 ∈ B`, then `(A, B) = (g_n(Q), g'(P))` for an almost-interlacing pair `(P, Q)` of `(k - 1)`-sets
in `C_{n-2}`, such that `n - 2 ∈ P`, or `P` and `Q` are vertices of `SG(n-3,k-1)` (`n = m + 2`). -/
theorem fill_inv {m k : ℕ} (hk : 2 ≤ k) (hm : 2 * k ≤ m) {A B : Finset ℕ} (h : AlmostInter (m + 2) k A B)
    (hnA : m + 2 ∈ A) (hmB : m + 1 ∈ B) :
    ∃ P Q, AlmostInter m (k - 1) P Q ∧ g (m + 2) Q = A ∧ g' (m + 2) (k - 1) P = B ∧
      (m ∈ P ∨ (IsV (m - 1) (k - 1) P ∧ IsV (m - 1) (k - 1) Q)) := by
  obtain ⟨⟨hAr, hAk, hAs, hAw⟩, ⟨hBr, hBk, hBs, hBw⟩, hdj⟩ := h.1
  have h1A : 1 ∉ A := fun h1 => hAw ⟨hnA, h1⟩
  have hnB : m + 2 ∉ B := Finset.disjoint_left.mp hdj hnA
  have hm1A : m + 1 ∉ A := fun h1 => hAs _ h1 hnA
  have hmB' : m ∉ B := fun h1 => hBs m h1 hmB
  -- `Q`
  have hAe : ∀ x ∈ A.erase (m + 2), 2 ≤ x ∧ x ≤ m := by
    intro x hx
    have h1 := Finset.mem_of_mem_erase hx
    have h2 := (Finset.mem_erase.mp hx).1
    have h3 := hAr x h1
    have h4 : x ≠ 1 := fun e => h1A (e ▸ h1)
    have h5 : x ≠ m + 1 := fun e => hm1A (e ▸ h1)
    omega
  obtain ⟨Q, hQ⟩ : ∃ Q, shift Q = A.erase (m + 2) :=
    ⟨_, shift_down (fun x hx => by have := hAe x hx; omega)⟩
  have hQA : ∀ z, z ∈ Q → z + 1 ∈ A ∧ z + 1 ≠ m + 2 := fun z hz => by
    have h1 : z + 1 ∈ A.erase (m + 2) := hQ ▸ succ_mem_shift.mpr hz
    exact ⟨Finset.mem_of_mem_erase h1, (Finset.mem_erase.mp h1).1⟩
  have hQr : ∀ z ∈ Q, 1 ≤ z ∧ z + 1 ≤ m := by
    intro z hz
    have := hAe (z + 1) (hQ ▸ succ_mem_shift.mpr hz)
    omega
  have hQV : IsV m (k - 1) Q := by
    refine ⟨fun z hz => by have := hQr z hz; omega, ?_, ?_, ?_⟩
    · rw [← card_shift, hQ, Finset.card_erase_of_mem hnA, hAk]
    · intro z hz hz1
      exact hAs _ (hQA z hz).1 (hQA _ hz1).1
    · rintro ⟨h1, -⟩
      have := hQr m h1
      omega
  have hgQ : g (m + 2) Q = A := by
    unfold g
    rw [ite_eq_right (fun h1 => by have := hQr _ h1; omega), hQ, Finset.insert_erase hnA]
  have hAeq : insert (m + 2) (shift Q) = A := by rw [hQ, Finset.insert_erase hnA]
  -- the part common to the two cases for `P`
  have main : ∀ y, (y = 1 ∨ y = m + 1) → y ∈ B → (∀ x ∈ B.erase y, 2 ≤ x ∧ x ≤ m + 1) →
      ∃ P, shift P = B.erase y ∧ (IsV m (k - 1) P → AlmostInter m (k - 1) P Q) := by
    intro y hy hyB hBe
    obtain ⟨P, hP⟩ : ∃ P, shift P = B.erase y :=
      ⟨_, shift_down (fun x hx => by have := hBe x hx; omega)⟩
    refine ⟨P, hP, fun hPV => ?_⟩
    have hBeq : insert y (shift P) = B := by rw [hP, Finset.insert_erase hyB]
    have hPQ : Disjoint P Q := by
      rw [Finset.disjoint_left]
      intro z hz hz'
      have h1 : z + 1 ∈ B := Finset.mem_of_mem_erase (hP ▸ succ_mem_shift.mpr hz)
      exact Finset.disjoint_left.mp hdj (hQA z hz').1 h1
    refine fill_core hk hy ⟨hPV, hQV, hPQ⟩ ?_ ?_ ?_
    · rw [hP]
      exact fun h1 => (Finset.mem_erase.mp h1).1 rfl
    · rw [hAeq, hBeq]
      exact h
    · rw [hBeq]
      exact hmB
  by_cases h1B : 1 ∈ B
  · -- `1 ∈ B`
    have h2B : 2 ∉ B := hBs 1 h1B
    have hBe : ∀ x ∈ B.erase 1, 2 ≤ x ∧ x ≤ m + 1 := by
      intro x hx
      have h1 := Finset.mem_of_mem_erase hx
      have h2 := (Finset.mem_erase.mp hx).1
      have h3 := hBr x h1
      have h4 : x ≠ m + 2 := fun e => hnB (e ▸ h1)
      omega
    obtain ⟨P, hP, hAI⟩ := main 1 (Or.inl rfl) h1B hBe
    have hPB : ∀ z, z ∈ P → z + 1 ∈ B ∧ 2 ≤ z + 1 ∧ z + 1 ≤ m + 1 := fun z hz => by
      have h1 : z + 1 ∈ B.erase 1 := hP ▸ succ_mem_shift.mpr hz
      exact ⟨Finset.mem_of_mem_erase h1, hBe _ h1⟩
    have hmP : m ∈ P := succ_mem_shift.mp (hP ▸ Finset.mem_erase.mpr ⟨by omega, hmB⟩)
    have hPV : IsV m (k - 1) P := by
      refine ⟨fun z hz => by have := hPB z hz; omega, ?_, fun z hz hz1 => hBs _ (hPB z hz).1 (hPB _ hz1).1, ?_⟩
      · rw [← card_shift, hP, Finset.card_erase_of_mem h1B, hBk]
      · rintro ⟨-, h1⟩
        exact h2B (hPB 1 h1).1
    refine ⟨P, Q, hAI hPV, hgQ, ?_, Or.inl hmP⟩
    unfold g'
    rw [show m + 2 - 3 = m - 1 by omega, ite_eq_right (not_isV_of_mem hmP)]
    unfold g
    rw [ite_eq_left (show m + 2 - 2 ∈ P by rwa [show m + 2 - 2 = m by omega]), hP, Finset.insert_erase h1B]
  · -- `1 ∉ B`
    have hBe' : ∀ x ∈ B.erase (m + 1), 2 ≤ x ∧ x + 1 ≤ m := by
      intro x hx
      have h1 := Finset.mem_of_mem_erase hx
      have h2 := (Finset.mem_erase.mp hx).1
      have h3 := hBr x h1
      have h4 : x ≠ m + 2 := fun e => hnB (e ▸ h1)
      have h5 : x ≠ 1 := fun e => h1B (e ▸ h1)
      have h6 : x ≠ m := fun e => hmB' (e ▸ h1)
      omega
    have hBe : ∀ x ∈ B.erase (m + 1), 2 ≤ x ∧ x ≤ m + 1 := fun x hx => by
      have := hBe' x hx
      omega
    obtain ⟨P, hP, hAI⟩ := main (m + 1) (Or.inr rfl) hmB hBe
    have hPB : ∀ z, z ∈ P → z + 1 ∈ B ∧ 2 ≤ z + 1 ∧ z + 2 ≤ m := fun z hz => by
      have h1 : z + 1 ∈ B.erase (m + 1) := hP ▸ succ_mem_shift.mpr hz
      have := hBe' _ h1
      exact ⟨Finset.mem_of_mem_erase h1, by omega, by omega⟩
    have hPk : P.card = k - 1 := by rw [← card_shift, hP, Finset.card_erase_of_mem hmB, hBk]
    have hPs : ∀ z ∈ P, z + 1 ∉ P := fun z hz hz1 => hBs _ (hPB z hz).1 (hPB _ hz1).1
    have hPV : IsV m (k - 1) P := by
      refine ⟨fun z hz => by have := hPB z hz; omega, hPk, hPs, ?_⟩
      rintro ⟨h1, -⟩
      have := hPB m h1
      omega
    have hPV1 : IsV (m - 1) (k - 1) P := by
      refine ⟨fun z hz => by have := hPB z hz; omega, hPk, hPs, ?_⟩
      rintro ⟨h1, -⟩
      have := hPB _ h1
      omega
    refine ⟨P, Q, hAI hPV, hgQ, ?_, Or.inr ⟨hPV1, ?_⟩⟩
    · unfold g'
      rw [show m + 2 - 3 = m - 1 by omega, ite_eq_left hPV1]
      unfold g
      rw [ite_eq_right (fun h1 => by have := hPB _ h1; omega), hP, show m + 2 - 1 = m + 1 by omega,
        Finset.insert_erase hmB]
    · refine ⟨fun z hz => by have := hQr z hz; omega, hQV.2.1, hQV.2.2.1, ?_⟩
      rintro ⟨h1, h2⟩
      have h3 : m ∈ A := by
        have := (hQA _ h1).1
        rwa [show m - 1 + 1 = m by omega] at this
      exact not_two hk hm h hnA hmB h1B h3 (hQA 1 h2).1

end SGCrit.QGXG
