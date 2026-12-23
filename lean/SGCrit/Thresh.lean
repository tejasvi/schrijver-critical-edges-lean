import SGCrit.CorL
import SGCrit.Main

/-!
# From finite certificate lists to all edges of one `SG(n,k)`

`covAll n As Bs small reg keys` checks, for every mask `a ∈ As` with bit `0` set and every mask `b ∈ Bs`, that if
`a, b` are disjoint, pass the alternation test, and (when `small`) have no three cyclically consecutive positions,
then `(a, b)` is a key of a certificate, or (when `reg`) one of `a, b` is regular. With complete vertex lists and
checked certificates, this gives a proper colouring of `SG(n,k) - VW` for every such edge `VW` with `0 ∈ V`
(`colorable_of_covAll`), and by rotation for every such edge (`colorable_of_covAll_rot`). A regular end is handled
by Theorem 1.1 (`colouring`).
-/

namespace SGCrit

/-- `(a, b)` is a key. -/
def memKey (keys : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  keys.any (fun p => Nat.beq p.1 a && Nat.beq p.2 b)

/-- The coverage check over `a ∈ As`, `b ∈ Bs`. -/
def covAll (n : ℕ) (As Bs : List ℕ) (small reg : Bool) (keys : List (ℕ × ℕ)) : Bool :=
  As.all (fun a => !(a.testBit 0) || Bs.all (fun b =>
    !(Nat.beq (Nat.land a b) 0) || !(altOK n a b) || (small && !(noThree n (Nat.lor a b))) ||
      memKey keys a b || (reg && (regOK n a || regOK n b))))

/-- A certificate: the two ends, the anchors and the colours. -/
abbrev Cert := ℕ × ℕ × List ℕ × List ℕ

/-- All certificates of a list pass `certOK`. -/
def certsOK (VL : List ℕ) (m : ℕ) (cs : List Cert) : Bool :=
  cs.all (fun c => certOK VL c.1 c.2.1 c.2.2.1 m c.2.2.2)

/-- The keys of a list of certificates. -/
def certKeys (cs : List Cert) : List (ℕ × ℕ) := cs.map (fun c => (c.1, c.2.1))

theorem certsOK_append (VL : List ℕ) (m : ℕ) (a b : List Cert) :
    certsOK VL m (a ++ b) = (certsOK VL m a && certsOK VL m b) := by
  simp [certsOK, List.all_append]

theorem card_pos_of_adj {n k : ℕ} {V W : SGVert n k} (hadj : (SG n k).Adj V W) : 1 ≤ k := by
  obtain ⟨hVW, _⟩ := hadj
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · exfalso
    apply hVW
    apply Subtype.ext
    rw [Finset.card_eq_zero.mp (V.2.1.trans h0), Finset.card_eq_zero.mp (W.2.1.trans h0)]
  · exact h0

theorem colorable_of_covAll {n k m : ℕ} {VL As Bs : List ℕ} (hVL : VertsComplete n k VL) {small reg : Bool}
    {cs : List Cert} (hcov : covAll n As Bs small reg (certKeys cs) = true) (hcs : certsOK VL m cs = true)
    (hm : reg = true → m = n - 2 * k + 1) (V W : SGVert n k) (hA : toMask V.1 ∈ As) (hB : toMask W.1 ∈ Bs)
    (h0 : 0 < n) (hV0 : (⟨0, h0⟩ : Fin n) ∈ V.1) (hadj : (SG n k).Adj V W) (hil : Interlacing V.1 W.1)
    (hsm : small = true → ¬ HasThree V.1 W.1) :
    ((SG n k).deleteEdges {s(V, W)}).Colorable m := by
  have hk := card_pos_of_adj hadj
  have hVne : V.1.Nonempty := by rw [← Finset.card_pos, V.2.1]; omega
  have hWne : W.1.Nonempty := by rw [← Finset.card_pos, W.2.1]; omega
  unfold covAll at hcov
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
  · unfold memKey certKeys at hkey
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
  · rw [hm hr]
    rcases hreg with hr1 | hr2
    · exact colouring n k V W (isRegular_of_regOK hr1) hadj
    · have := colouring n k W V (isRegular_of_regOK hr2) hadj.symm
      rwa [Sym2.eq_swap] at this

/-- The rotated form: every edge `VW` with the stated properties, after rotating `V` to contain `0`. -/
theorem colorable_of_covAll_rot {n k m : ℕ} {VL : List ℕ} (hVL : VertsComplete n k VL) {small reg : Bool}
    {cs : List Cert} (hcov : covAll n VL VL small reg (certKeys cs) = true) (hcs : certsOK VL m cs = true)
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
  exact colorable_of_covAll hVL hcov hcs hm (rotV r V) (rotV r W)
    (mem_of_vertsComplete hVL _) (mem_of_vertsComplete hVL _) hn hr (rotV_adj r hadj) (hil.rotSet r)
    (fun hs h3 => hsm hs (hasThree_of_rotSet r h3))

end SGCrit
