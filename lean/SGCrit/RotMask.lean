import SGCrit.Thresh

/-!
# Certificates up to rotation

`rotMask n r m` is the mask of the rotation by `r` of the set with mask `m`; `toMask_rotSet` relates it to
`rotSet`. `covAllR` is `covAll` with keys taken up to rotation: an edge `(a, b)` is covered if some rotation that
moves an element of `a` (resp. `b`) to `0` turns `(a, b)` (resp. `(b, a)`) into a key. With checked certificates
this colours `SG(n,k) - VW` for every edge `VW` it covers (`colorable_of_covAllR_rot`), by rotating the
colouring of the key edge back (`colorable_of_rot`).
-/

namespace SGCrit

/-- The mask of the rotation by `r` of the set of positions `< n` with mask `m`. -/
def rotMask (n r m : ℕ) : ℕ :=
  (List.range n).foldr (fun i acc => if m.testBit i then 2 ^ ((i + r) % n) ||| acc else acc) 0

theorem testBit_rotMask_aux (n r m j : ℕ) (l : List ℕ) :
    (l.foldr (fun i acc => if m.testBit i then 2 ^ ((i + r) % n) ||| acc else acc) 0).testBit j = true ↔
      ∃ i ∈ l, m.testBit i = true ∧ (i + r) % n = j := by
  induction l with
  | nil => simp [Nat.zero_testBit]
  | cons a l ih =>
    simp only [List.foldr_cons, List.mem_cons]
    by_cases ha : m.testBit a = true
    · simp only [ha, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, ih]
      constructor
      · rintro (h | ⟨i, hi, hb, he⟩)
        · exact ⟨a, Or.inl rfl, ha, h⟩
        · exact ⟨i, Or.inr hi, hb, he⟩
      · rintro ⟨i, (rfl | hi), hb, he⟩
        · exact Or.inl he
        · exact Or.inr ⟨i, hi, hb, he⟩
    · have ha' : m.testBit a = false := by simpa using ha
      simp only [ha', Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · rintro ⟨i, hi, hb, he⟩
        exact ⟨i, Or.inr hi, hb, he⟩
      · rintro ⟨i, (rfl | hi), hb, he⟩
        · exact absurd hb ha
        · exact ⟨i, hi, hb, he⟩

theorem toMask_rotSet {n : ℕ} (r : ℕ) (A : Finset (Fin n)) : toMask (rotSet r A) = rotMask n r (toMask A) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Bool.eq_iff_iff, testBit_toMask, rotMask, testBit_rotMask_aux]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨a, ha, rfl⟩ := mem_rotSet.mp hy
    exact ⟨a.val, List.mem_range.mpr a.isLt, (testBit_toMask_fin A a).mpr ha, rfl⟩
  · rintro ⟨i, hi, hb, rfl⟩
    have hin := List.mem_range.mp hi
    exact ⟨rot r ⟨i, hin⟩, rot_mem_rotSet.mpr ((testBit_toMask_fin A ⟨i, hin⟩).mp hb), rfl⟩

/-- `(a, b)` is a key up to a rotation moving an element of `a` to `0`, or `(b, a)` is a key up to a rotation moving
an element of `b` to `0`. -/
def memKeyRot (n : ℕ) (keys : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  (List.range n).any (fun i =>
    (a.testBit i && memKey keys (rotMask n ((n - i) % n) a) (rotMask n ((n - i) % n) b)) ||
      (b.testBit i && memKey keys (rotMask n ((n - i) % n) b) (rotMask n ((n - i) % n) a)))

/-- The coverage check with keys up to rotation. -/
def covAllR (n : ℕ) (As Bs : List ℕ) (small reg : Bool) (keys : List (ℕ × ℕ)) : Bool :=
  As.all (fun a => !(a.testBit 0) || Bs.all (fun b =>
    !(Nat.beq (Nat.land a b) 0) || !(altOK n a b) || (small && !(noThree n (Nat.lor a b))) ||
      memKeyRot n keys a b || (reg && (regOK n a || regOK n b))))

theorem colorable_of_key {n k m : ℕ} {VL : List ℕ} (hVL : VertsComplete n k VL) {cs : List Cert}
    (hcs : certsOK VL m cs = true) (V W : SGVert n k)
    (hkey : memKey (certKeys cs) (toMask V.1) (toMask W.1) = true) :
    ((SG n k).deleteEdges {s(V, W)}).Colorable m := by
  unfold memKey certKeys at hkey
  rw [List.any_eq_true] at hkey
  obtain ⟨p, hp, hpk⟩ := hkey
  rw [List.mem_map] at hp
  obtain ⟨c, hc, rfl⟩ := hp
  rw [Bool.and_eq_true] at hpk
  have e1 : c.1 = toMask V.1 := Nat.eq_of_beq_eq_true hpk.1
  have e2 : c.2.1 = toMask W.1 := Nat.eq_of_beq_eq_true hpk.2
  unfold certsOK at hcs
  rw [List.all_eq_true] at hcs
  have hc' := hcs c hc
  rw [e1, e2] at hc'
  exact colorable_of_certOK hVL V W _ _ _ hc'

theorem colorable_of_memKeyRot {n k m : ℕ} {VL : List ℕ} (hVL : VertsComplete n k VL) {cs : List Cert}
    (hcs : certsOK VL m cs = true) (V W : SGVert n k)
    (h : memKeyRot n (certKeys cs) (toMask V.1) (toMask W.1) = true) :
    ((SG n k).deleteEdges {s(V, W)}).Colorable m := by
  unfold memKeyRot at h
  rw [List.any_eq_true] at h
  obtain ⟨i, -, hi⟩ := h
  set r := (n - i) % n
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hi
  apply colorable_of_rot r
  rcases hi with ⟨-, hk⟩ | ⟨-, hk⟩
  · rw [← toMask_rotSet, ← toMask_rotSet] at hk
    exact colorable_of_key hVL hcs (rotV r V) (rotV r W) hk
  · rw [← toMask_rotSet, ← toMask_rotSet] at hk
    have := colorable_of_key hVL hcs (rotV r W) (rotV r V) hk
    rwa [Sym2.eq_swap] at this

theorem colorable_of_covAllR {n k m : ℕ} {VL As Bs : List ℕ} (hVL : VertsComplete n k VL) {small reg : Bool}
    {cs : List Cert} (hcov : covAllR n As Bs small reg (certKeys cs) = true) (hcs : certsOK VL m cs = true)
    (hm : reg = true → m = n - 2 * k + 1) (V W : SGVert n k) (hA : toMask V.1 ∈ As) (hB : toMask W.1 ∈ Bs)
    (h0 : 0 < n) (hV0 : (⟨0, h0⟩ : Fin n) ∈ V.1) (hadj : (SG n k).Adj V W) (hil : Interlacing V.1 W.1)
    (hsm : small = true → ¬ HasThree V.1 W.1) :
    ((SG n k).deleteEdges {s(V, W)}).Colorable m := by
  have hk := card_pos_of_adj hadj
  have hVne : V.1.Nonempty := by rw [← Finset.card_pos, V.2.1]; omega
  have hWne : W.1.Nonempty := by rw [← Finset.card_pos, W.2.1]; omega
  unfold covAllR at hcov
  rw [List.all_eq_true] at hcov
  have h1 := hcov _ hA
  have hbit : (toMask V.1).testBit 0 = true := (testBit_toMask_fin V.1 ⟨0, h0⟩).mpr hV0
  rw [hbit, Bool.not_true, Bool.false_or, List.all_eq_true] at h1
  have h2 := h1 _ hB
  rw [toMask_land_eq_zero hadj.2, altOK_of_interlacing hadj.2 hVne hWne hil] at h2
  simp only [Nat.beq_refl, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true'] at h2
  rcases h2 with ((⟨hs, hnt⟩ | hkey) | ⟨hr, hreg⟩)
  · exact absurd (noThree_of (hsm hs)) (by rw [hnt]; exact Bool.false_ne_true)
  · exact colorable_of_memKeyRot hVL hcs V W hkey
  · rw [hm hr]
    rcases hreg with hr1 | hr2
    · exact colouring n k V W (isRegular_of_regOK hr1) hadj
    · have := colouring n k W V (isRegular_of_regOK hr2) hadj.symm
      rwa [Sym2.eq_swap] at this

/-- The rotated form: every edge `VW` with the stated properties. -/
theorem colorable_of_covAllR_rot {n k m : ℕ} {VL : List ℕ} (hVL : VertsComplete n k VL) {small reg : Bool}
    {cs : List Cert} (hcov : covAllR n VL VL small reg (certKeys cs) = true) (hcs : certsOK VL m cs = true)
    (hm : reg = true → m = n - 2 * k + 1) (V W : SGVert n k) (hadj : (SG n k).Adj V W)
    (hil : Interlacing V.1 W.1) (hsm : small = true → ¬ HasThree V.1 W.1) :
    ((SG n k).deleteEdges {s(V, W)}).Colorable m := by
  have hk := card_pos_of_adj hadj
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      obtain ⟨v, -⟩ : V.1.Nonempty := by rw [← Finset.card_pos, V.2.1]; omega
      exact absurd v.isLt (Nat.not_lt_zero _)
    · exact h
  obtain ⟨r, hr⟩ := exists_rot_zero V hk hn
  apply colorable_of_rot r
  exact colorable_of_covAllR hVL hcov hcs hm (rotV r V) (rotV r W)
    (mem_of_vertsComplete hVL _) (mem_of_vertsComplete hVL _) hn hr (rotV_adj r hadj) (hil.rotSet r)
    (fun hs h3 => hsm hs (hasThree_of_rotSet r h3))

end SGCrit
