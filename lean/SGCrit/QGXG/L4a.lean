import SGCrit.QGXG.L3b

/-!
# Section 9: tools for Lemma 9.7

The shift `Y + 1` (`shift`), the maps `g_m` (`g`), the shifted list of control pairs (`shiftP`), the symmetry of
almost-interlacing (`almostInter_symm`), the shifted control system (`cs_shift`) and the invariant at shifted
points (`F_shift`).
-/

namespace SGCrit.QGXG

/-- `Y + 1 = {y + 1 : y ∈ Y}`. -/
def shift (Y : Finset ℕ) : Finset ℕ := Y.image (· + 1)

/-- `g_m(Y) = (Y + 1) ∪ {1}` if `m - 2 ∈ Y`, and `(Y + 1) ∪ {m}` otherwise. -/
def g (m : ℕ) (Y : Finset ℕ) : Finset ℕ := if m - 2 ∈ Y then insert 1 (shift Y) else insert m (shift Y)

/-- The control pairs shifted by one: `(c_i + 1, d_i + 1)`. -/
def shiftP (L : List (ℕ × ℕ)) : List (ℕ × ℕ) := L.map (fun p => (p.1 + 1, p.2 + 1))

theorem succ_mem_shift {Y : Finset ℕ} {y : ℕ} : y + 1 ∈ shift Y ↔ y ∈ Y := by
  simp [shift]

theorem mem_shift {Y : Finset ℕ} {z : ℕ} : z ∈ shift Y ↔ ∃ y ∈ Y, y + 1 = z := by
  simp [shift]

theorem card_shift (Y : Finset ℕ) : (shift Y).card = Y.card :=
  Finset.card_image_of_injective _ (add_left_injective 1)

theorem shift_union (A B : Finset ℕ) : shift (A ∪ B) = shift A ∪ shift B := Finset.image_union _ _

theorem rk_shift (S : Finset ℕ) (z : ℕ) : rk (shift S) (z + 1) = rk S z := by
  unfold rk shift
  have h : (S.image (· + 1)).filter (fun s => s ≤ z + 1) = (S.filter (fun s => s ≤ z)).image (· + 1) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, hw⟩
      exact ⟨s, ⟨hs, by omega⟩, rfl⟩
    · rintro ⟨s, ⟨hs, hsz⟩, rfl⟩
      exact ⟨⟨s, hs, rfl⟩, by omega⟩
  rw [h, Finset.card_image_of_injective _ (add_left_injective 1)]

theorem cD_shift (L : List (ℕ × ℕ)) (z : ℕ) : cD (shiftP L) (z + 1) = cD L z := by
  simp [cD, shiftP, List.countP_map, Function.comp_def]

theorem cC_shift (L : List (ℕ × ℕ)) (z : ℕ) : cC (shiftP L) (z + 1) = cC L z := by
  simp [cC, shiftP, List.countP_map, Function.comp_def]

theorem length_shiftP (L : List (ℕ × ℕ)) : (shiftP L).length = L.length := by simp [shiftP]

theorem mem_shiftP {L : List (ℕ × ℕ)} {p : ℕ × ℕ} : p ∈ shiftP L ↔ ∃ q ∈ L, (q.1 + 1, q.2 + 1) = p := by
  simp [shiftP]

theorem CS.symm {n k : ℕ} {A B : Finset ℕ} {L : List (ℕ × ℕ)} (h : CS n k A B L) : CS n k B A L :=
  ⟨h.c_lt, h.d_gt, h.c_mem, h.d_mem, fun p hp => ⟨(h.notin p hp).2.1, (h.notin p hp).1, (h.notin p hp).2.2.2,
    (h.notin p hp).2.2.1⟩, h.cntB, h.cntA⟩

theorem IsPair.symm {n k : ℕ} {A B : Finset ℕ} (h : IsPair n k A B) : IsPair n k B A :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- The invariant of the reversed pair: on `A ∪ B` it differs from that of `(A, B)` by one, modulo `2`. -/
theorem F_symm {A B : Finset ℕ} {L : List (ℕ × ℕ)} (hdisj : Disjoint A B) {z : ℕ} (hz : z ∈ A ∪ B) :
    (F B A L z + 1) % 2 = F A B L z % 2 := by
  unfold F ind
  rw [Finset.union_comm B A]
  rcases Finset.mem_union.mp hz with h | h
  · have h' : z ∉ B := Finset.disjoint_left.mp hdisj h
    simp only [h, h', ite_true, ite_false]
    omega
  · have h' : z ∉ A := fun h'' => Finset.disjoint_left.mp hdisj h'' h
    simp only [h, h', ite_true, ite_false]
    omega

/-- **Symmetry.** Almost-interlacing is symmetric in the two sets. -/
theorem almostInter_symm {n k : ℕ} {A B : Finset ℕ} (h : AlmostInter n k A B) : AlmostInter n k B A := by
  obtain ⟨hp, L, hcs, halt⟩ := h
  have hF := (altOK_iff_F hp hcs).mp halt
  refine ⟨hp.symm, L, hcs.symm, (altOK_iff_F hp.symm hcs.symm).mpr ?_⟩
  intro x hx y hy
  rw [Finset.union_comm] at hx hy
  have h1 := F_symm (L := L) hp.2.2 hx
  have h2 := F_symm (L := L) hp.2.2 hy
  have h3 := hF x hx y hy
  omega

/-- The shifted control system: if `L` is a control system for `(Q, P)` in `C_m` with all `d_i ≤ m - 2`, and
`x, y ∈ {1, m + 1, m + 2}` lie outside `Q + 1` and `P + 1`, then the shifted list is a control system for
`(Q + 1 ∪ {x}, P + 1 ∪ {y})` in `C_{m+2}`. -/
theorem cs_shift {m k : ℕ} {P Q : Finset ℕ} {L : List (ℕ × ℕ)} {x y : ℕ} (hk : 2 ≤ k)
    (hcs : CS m (k - 1) Q P L) (hdm : ∀ q ∈ L, q.2 + 2 ≤ m)
    (hx : x = 1 ∨ x = m + 1 ∨ x = m + 2) (hy : y = 1 ∨ y = m + 1 ∨ y = m + 2)
    (hxQ : x ∉ shift Q) (hyP : y ∉ shift P) :
    CS (m + 2) k (insert x (shift Q)) (insert y (shift P)) (shiftP L) := by
  have hsh : ∀ (Y : Finset ℕ) (q : ℕ × ℕ), (shift Y).filter (fun z => inDC (q.1 + 1) (q.2 + 1) z) =
      shift (Y.filter (fun z => inDC q.1 q.2 z)) := by
    intro Y q
    ext w
    unfold shift
    rw [Finset.mem_filter, Finset.mem_image, Finset.mem_image]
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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (shiftP L).map Prod.fst = (L.map Prod.fst).map (· + 1) by simp [shiftP, Function.comp_def]]
    exact List.pairwise_map.mpr (hcs.c_lt.imp (fun hab => by omega))
  · rw [show (shiftP L).map Prod.snd = (L.map Prod.snd).map (· + 1) by simp [shiftP, Function.comp_def]]
    exact List.pairwise_map.mpr (hcs.d_gt.imp (fun hab => by omega))
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_shiftP.mp hp
    have := hcs.c_mem q hq
    dsimp only
    omega
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_shiftP.mp hp
    have := hcs.d_mem q hq
    have := hdm q hq
    dsimp only
    omega
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_shiftP.mp hp
    obtain ⟨n1, n2, n3, n4⟩ := hcs.notin q hq
    have hc := hcs.c_mem q hq
    have hd := hcs.d_mem q hq
    have hd2 := hdm q hq
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.mem_insert, succ_mem_shift]
      rintro (h | h)
      · omega
      · exact n1 h
    · rw [Finset.mem_insert, succ_mem_shift]
      rintro (h | h)
      · omega
      · exact n2 h
    · rw [Finset.mem_insert, succ_mem_shift]
      rintro (h | h)
      · omega
      · exact n3 h
    · rw [Finset.mem_insert, succ_mem_shift]
      rintro (h | h)
      · omega
      · exact n4 h
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_shiftP.mp hp
    have hd := hcs.d_mem q hq
    dsimp only
    have hxI : inDC (q.1 + 1) (q.2 + 1) x := by
      show q.2 + 1 ≤ x ∨ x ≤ q.1 + 1
      omega
    have hnot : x ∉ (shift Q).filter (fun z => inDC (q.1 + 1) (q.2 + 1) z) :=
      fun h => hxQ (Finset.mem_filter.mp h).1
    rw [Finset.filter_insert, ite_eq_left hxI, Finset.card_insert_of_notMem hnot, hsh, card_shift, hcs.cntA q hq]
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_shiftP.mp hp
    have hd := hcs.d_mem q hq
    dsimp only
    have hyI : inDC (q.1 + 1) (q.2 + 1) y := by
      show q.2 + 1 ≤ y ∨ y ≤ q.1 + 1
      omega
    have hnot : y ∉ (shift P).filter (fun z => inDC (q.1 + 1) (q.2 + 1) z) :=
      fun h => hyP (Finset.mem_filter.mp h).1
    rw [Finset.filter_insert, ite_eq_left hyI, Finset.card_insert_of_notMem hnot, hsh, card_shift, hcs.cntB q hq]

/-- The invariant at shifted points: for `z ∈ Q ∪ P ⊆ [m]`, with `x, y ∈ {1, m + 1, m + 2}` outside `(Q ∪ P) + 1`,
`F(z + 1)` of the new pair equals `F(z)` of `(Q, P)` plus the number of `x, y` equal to `1`. -/
theorem F_shift {m : ℕ} {P Q : Finset ℕ} {L : List (ℕ × ℕ)} {x y : ℕ} (hxy : x ≠ y)
    (hx : x = 1 ∨ x = m + 1 ∨ x = m + 2) (hy : y = 1 ∨ y = m + 1 ∨ y = m + 2)
    (hxS : x ∉ shift (Q ∪ P)) (hyS : y ∉ shift (Q ∪ P)) {z : ℕ} (hz : z ∈ Q ∪ P) (hzm : z ≤ m) :
    F (insert x (shift Q)) (insert y (shift P)) (shiftP L) (z + 1) =
      F Q P L z + (if x = 1 then 1 else 0) + (if y = 1 then 1 else 0) := by
  have hzS : z + 1 ∈ shift (Q ∪ P) := succ_mem_shift.mpr hz
  have hzx : z + 1 ≠ x := fun h => hxS (h ▸ hzS)
  have hzy : z + 1 ≠ y := fun h => hyS (h ▸ hzS)
  have hU : insert x (shift Q) ∪ insert y (shift P) = insert x (insert y (shift (Q ∪ P))) := by
    rw [shift_union]
    ext w
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto
  have hind : ind (insert x (shift Q)) (z + 1) = ind Q z := by
    unfold ind
    simp [Finset.mem_insert, succ_mem_shift, hzx]
  have hyS' : y ∉ shift (Q ∪ P) := hyS
  have hxS' : x ∉ insert y (shift (Q ∪ P)) := by
    rw [Finset.mem_insert]
    rintro (h | h)
    · exact hxy h
    · exact hxS h
  have hrk : rk (insert x (shift Q) ∪ insert y (shift P)) (z + 1) =
      rk (Q ∪ P) z + (if x = 1 then 1 else 0) + (if y = 1 then 1 else 0) := by
    rw [hU]
    have hr0 := rk_shift (Q ∪ P) z
    have hry : rk (insert y (shift (Q ∪ P))) (z + 1) = rk (Q ∪ P) z + (if y = 1 then 1 else 0) := by
      by_cases hy1 : y = 1
      · have e : (if y = 1 then 1 else 0) = 1 := by simp [hy1]
        rw [rk_insert_of_le hyS' (by omega), hr0]
        omega
      · have e : (if y = 1 then 1 else 0) = 0 := by simp [hy1]
        rw [rk_insert_of_lt (by omega), hr0]
        omega
    by_cases hx1 : x = 1
    · have e : (if x = 1 then 1 else 0) = 1 := by simp [hx1]
      rw [rk_insert_of_le hxS' (by omega), hry]
      omega
    · have e : (if x = 1 then 1 else 0) = 0 := by simp [hx1]
      rw [rk_insert_of_lt (by omega), hry]
      omega
  unfold F
  rw [hind, cD_shift, cC_shift, hrk]
  omega

end SGCrit.QGXG
