import SGCrit.QGXG.Const

/-!
# Section 9: tools for the closure lemmas

Counting lemmas for the rank `rk` and the counts `cD`, `cC` under the changes made by the closure lemmas; the
translation between alternators and the invariant `F` for pairs (`altOK_iff_F`); the closure maps `core` and `cl`;
and the effect of moving an element `a` of the first set to the new position `m + 1` on a control system
(`cs_move`).
-/

namespace SGCrit.QGXG

/-- `core(A) = A ∖ {1}` if `1 ∈ A`, and `A ∖ {max A}` otherwise. -/
def core (A : Finset ℕ) : Finset ℕ := if 1 ∈ A then A.erase 1 else A.erase (A.sup id)

/-- `cl A m = core(A) ∪ {m}`. -/
def cl (A : Finset ℕ) (m : ℕ) : Finset ℕ := insert m (core A)

/-- The map sending `a` to `b` and fixing everything else. -/
def swapTo (a b x : ℕ) : ℕ := if x = a then b else x

theorem swapTo_eq (a b : ℕ) : swapTo a b a = b := by simp [swapTo]

theorem swapTo_ne {a b x : ℕ} (h : x ≠ a) : swapTo a b x = x := by simp [swapTo, h]

theorem CS.lt {n k : ℕ} {A B : Finset ℕ} {P : List (ℕ × ℕ)} (h : CS n k A B P) : ∀ p ∈ P, p.1 < p.2 := by
  intro p hp
  have h1 := h.c_mem p hp
  have h2 := h.d_mem p hp
  omega

theorem IsPair.card_union {n k : ℕ} {A B : Finset ℕ} (h : IsPair n k A B) : (A ∪ B).card = 2 * k := by
  rw [Finset.card_union_of_disjoint h.2.2, h.1.2.1, h.2.1.2.1]
  omega

theorem altOK_iff_F {n k : ℕ} {A B : Finset ℕ} {P : List (ℕ × ℕ)} (hp : IsPair n k A B) (hcs : CS n k A B P) :
    AltOK A B P ↔ ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, F A B P x % 2 = F A B P y % 2 :=
  altOK_iff_const hcs.lt (by rw [hp.card_union]; omega)

theorem IsV.succ {n k : ℕ} {X : Finset ℕ} (h : IsV n k X) : IsV (n + 1) k X := by
  obtain ⟨h1, h2, h3, -⟩ := h
  refine ⟨fun x hx => ⟨(h1 x hx).1, by have := (h1 x hx).2; omega⟩, h2, h3, ?_⟩
  rintro ⟨hn, -⟩
  have := (h1 _ hn).2
  omega

/-- Constancy of the parity transfers along a map that shifts the function by a constant. -/
theorem const_transfer {S S' : Finset ℕ} {G G' : ℕ → ℕ} (ψ : ℕ → ℕ) (e : ℕ) (hψ : ∀ x ∈ S', ψ x ∈ S)
    (hG : ∀ x ∈ S', G' x % 2 = (G (ψ x) + e) % 2) (hc : ∀ x ∈ S, ∀ y ∈ S, G x % 2 = G y % 2) :
    ∀ x ∈ S', ∀ y ∈ S', G' x % 2 = G' y % 2 := by
  intro x hx y hy
  rw [hG x hx, hG y hy]
  have := hc _ (hψ x hx) _ (hψ y hy)
  omega

theorem rk_insert_of_lt {T : Finset ℕ} {a z : ℕ} (h : z < a) : rk (insert a T) z = rk T z := by
  unfold rk
  rw [Finset.filter_insert, ite_eq_right (show ¬ (a ≤ z) by omega)]

theorem rk_insert_of_le {T : Finset ℕ} {a z : ℕ} (ha : a ∉ T) (h : a ≤ z) : rk (insert a T) z = rk T z + 1 := by
  unfold rk
  rw [Finset.filter_insert, ite_eq_left h, Finset.card_insert_of_notMem]
  intro h'
  exact ha (Finset.mem_filter.mp h').1

theorem rk_erase_of_lt {T : Finset ℕ} {a z : ℕ} (h : z < a) : rk (T.erase a) z = rk T z := by
  unfold rk
  rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
  rw [Finset.mem_filter]
  omega

theorem rk_erase_of_le {T : Finset ℕ} {a z : ℕ} (ha : a ∈ T) (h : a ≤ z) : rk (T.erase a) z + 1 = rk T z := by
  unfold rk
  rw [Finset.filter_erase, Finset.card_erase_add_one]
  exact Finset.mem_filter.mpr ⟨ha, h⟩

theorem cD_cons (c d : ℕ) (P : List (ℕ × ℕ)) (z : ℕ) :
    cD ((c, d) :: P) z = cD P z + (if d ≤ z then 1 else 0) := by
  simp [cD, List.countP_cons]

theorem cC_cons (c d : ℕ) (P : List (ℕ × ℕ)) (z : ℕ) :
    cC ((c, d) :: P) z = cC P z + (if z ≤ c then 1 else 0) := by
  simp [cC, List.countP_cons]

theorem cD_all {P : List (ℕ × ℕ)} {z : ℕ} (h : ∀ p ∈ P, p.2 ≤ z) : cD P z = P.length :=
  List.countP_eq_length.mpr (fun p hp => by simpa using h p hp)

theorem cD_none {P : List (ℕ × ℕ)} {z : ℕ} (h : ∀ p ∈ P, z < p.2) : cD P z = 0 :=
  List.countP_eq_zero.mpr (fun p hp => by have := h p hp; simp only [decide_eq_true_eq]; omega)

theorem cC_all {P : List (ℕ × ℕ)} {z : ℕ} (h : ∀ p ∈ P, z ≤ p.1) : cC P z = P.length :=
  List.countP_eq_length.mpr (fun p hp => by simpa using h p hp)

theorem cC_none {P : List (ℕ × ℕ)} {z : ℕ} (h : ∀ p ∈ P, p.1 < z) : cC P z = 0 :=
  List.countP_eq_zero.mpr (fun p hp => by have := h p hp; simp only [decide_eq_true_eq]; omega)

/-- Moving `a ∈ C` to the new position `m + 1` keeps a control system when every interval `[d_i, c_i]` contains
`a` and all `d_i ≤ m`. -/
theorem cs_move {m k : ℕ} {C B : Finset ℕ} {P : List (ℕ × ℕ)} {a : ℕ} (hcs : CS (m + 1) k C B P) (ha : a ∈ C)
    (hint : ∀ p ∈ P, inDC p.1 p.2 a) (hd : ∀ p ∈ P, p.2 ≤ m) (hk : k ≤ m) (hCm : ∀ x ∈ C, x ≤ m) :
    CS (m + 1) k (insert (m + 1) (C.erase a)) B P := by
  refine ⟨hcs.c_lt, hcs.d_gt, hcs.c_mem, hcs.d_mem, ?_, ?_, hcs.cntB⟩
  · intro p hp
    obtain ⟨n1, n2, n3, n4⟩ := hcs.notin p hp
    have hc := hcs.c_mem p hp
    have hdm := hd p hp
    refine ⟨?_, n2, ?_, n4⟩
    · rw [Finset.mem_insert, Finset.mem_erase]
      rintro (h | ⟨-, h⟩)
      · omega
      · exact n1 h
    · rw [Finset.mem_insert, Finset.mem_erase]
      rintro (h | ⟨-, h⟩)
      · omega
      · exact n3 h
  · intro p hp
    have hq : inDC p.1 p.2 (m + 1) := Or.inl (by have := hcs.d_mem p hp; omega)
    have haq : a ∈ C.filter (fun z => inDC p.1 p.2 z) := Finset.mem_filter.mpr ⟨ha, hint p hp⟩
    have hnot : m + 1 ∉ (C.filter (fun z => inDC p.1 p.2 z)).erase a := by
      intro h
      have := hCm _ (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
      omega
    rw [Finset.filter_insert, ite_eq_left hq, Finset.filter_erase, Finset.card_insert_of_notMem hnot,
      Finset.card_erase_add_one haq]
    exact hcs.cntA p hp

/-- The union after moving `a ∈ C`, `a ∉ B`, to `m + 1`. -/
theorem union_move {C B : Finset ℕ} {a m : ℕ} (haB : a ∉ B) :
    insert m (C.erase a) ∪ B = insert m ((C ∪ B).erase a) := by
  ext x
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ((h | ⟨h1, h⟩) | h)
    · exact Or.inl h
    · exact Or.inr ⟨h1, Or.inl h⟩
    · exact Or.inr ⟨fun h' => haB (h' ▸ h), Or.inr h⟩
  · rintro (h | ⟨h1, h | h⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨h1, h⟩)
    · exact Or.inr h

theorem ind_move {C : Finset ℕ} {a m x : ℕ} (hxm : x ≠ m) (hxa : x ≠ a) : ind (insert m (C.erase a)) x = ind C x := by
  unfold ind
  simp [Finset.mem_insert, Finset.mem_erase, hxm, hxa]

theorem ind_move_top {C : Finset ℕ} {a m : ℕ} : ind (insert m (C.erase a)) m = 1 := by
  simp [ind]

end SGCrit.QGXG
