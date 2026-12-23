import SGCrit.SixD

/-!
# Theorem 1.3: the remaining cases and the final statements (Section 6 of the note)

* `k1111v`: four runs of one element, exactly two odd components, one of them `{1} ⊆ V`: Lemma 6.1 with three
  special edges if the other odd component is a single position, otherwise `V` is regular and Theorem 1.1 applies.
* `k1111t`: exactly two odd components. If some element of `V` has both neighbours in `D`, it is rotated to `1` and
  `k1111v` applies. Otherwise `W` is regular, and Theorem 1.1 applies with `V` and `W` exchanged.
* `k1111`: four runs of one element. All components even: `V` is regular and Theorem 1.1 applies. All odd: Lemma 6.1
  (`k1111o`, after exchanging `V` and `W` if `1 ∈ W`). Exactly two odd: `k1111t`.
* `colorable`: every normalised edge.
* `exists_norm6`, `colouring6_last`: the rotation that puts an element of `D` whose predecessor is not in `D` at `0`.
* `colouring6 : stmt_colouring6` (with no named input) and `thm13 : stmt_thm13`.
-/

namespace SGCrit

variable {n k : ℕ}

namespace Norm6

variable (N : Norm6 n k)

/-- Four runs of one element, `a = 2` with `1 ∈ V`, and exactly two odd components. -/
theorem k1111v (ha2 : N.a = 2) (hb : N.a + 2 ≤ N.b) (hc : N.b + 2 ≤ N.c) (q1 : Fin n) (hq1 : q1.val = 1)
    (h1V : q1 ∈ N.V.1)
    (hnot : ¬ ((N.b - N.a - 1) % 2 = 1 ∧ (N.c - N.b - 1) % 2 = 1 ∧ (n - N.c - 1) % 2 = 1)) :
    ((SG n k).deleteEdges {s(N.V, N.W)}).Colorable 5 := by
  have hn := N.hn
  have hcn := N.hc
  by_cases s1 : N.b - N.a - 1 = 1
  · exact N.k1111A ha2 (by omega) (by omega) (by omega) (by omega) q1 hq1 h1V
  by_cases s2 : N.c - N.b - 1 = 1
  · exact N.k1111C ha2 (by omega) (by omega) (by omega) (by omega) q1 hq1 h1V
  by_cases s3 : n - N.c - 1 = 1
  · exact N.k1111B ha2 (by omega) hc (by omega) (by omega) (by omega) q1 hq1 h1V
  -- the only component of one position is `{1}`, so `V` is regular
  refine N.thm11_of (by omega) hb hc (fun w hw => ?_)
  have hwVW : w ∈ N.V.1 ∪ N.W.1 := Finset.mem_union_right _ hw
  have hwD := N.notD hwVW
  by_contra h
  obtain ⟨h1, h2⟩ := not_or.mp h
  have g1 := (N.hD _).mp h1
  have g2 := (N.hD _).mp h2
  obtain ⟨hp, hs⟩ := nbr_vals w (by omega)
  have hwq : w = q1 := Fin.ext (by omega)
  rw [hwq] at hw
  exact Finset.disjoint_left.mp N.hd h1V hw

/-- Four runs of one element and exactly two odd components. If some element of `V` has both neighbours in `D`,
rotate it to `1` and apply `k1111v` (Lemma 6.1 with three special edges, or `V` regular). Otherwise `W` is regular,
and Theorem 1.1 applies with `V` and `W` exchanged. -/
theorem k1111t (ha2 : 2 ≤ N.a) (hb : N.a + 2 ≤ N.b) (hc : N.b + 2 ≤ N.c)
    (htwo : ¬ ((N.a - 0 - 1) % 2 = 1 ∧ (N.b - N.a - 1) % 2 = 1 ∧ (N.c - N.b - 1) % 2 = 1 ∧
      (n - N.c - 1) % 2 = 1))
    (hsome : (N.a - 0 - 1) % 2 = 1 ∨ (N.b - N.a - 1) % 2 = 1 ∨ (N.c - N.b - 1) % 2 = 1 ∨
      (n - N.c - 1) % 2 = 1) :
    ((SG n k).deleteEdges {s(N.V, N.W)}).Colorable 5 := by
  have hn := N.hn
  have hcn := N.hc
  by_cases hv : ∃ v : Fin n, v ∈ N.V.1 ∧ cycPred v ∉ N.V.1 ∪ N.W.1 ∧ cycSucc v ∉ N.V.1 ∪ N.W.1
  · obtain ⟨v, hvV, hv1, hv2⟩ := hv
    have hvD := N.notD (Finset.mem_union_left _ hvV)
    have g1 := (N.hD _).mp hv1
    have g2 := (N.hD _).mp hv2
    obtain ⟨hp, hs⟩ := nbr_vals v (by omega)
    have hpos : v.val = 1 ∨ v.val = N.a + 1 ∨ v.val = N.b + 1 ∨ v.val = N.c + 1 := by omega
    rcases hpos with h | h | h | h
    · exact N.k1111v (by omega) hb hc v h hvV (by omega)
    · -- rotate `a` to `0`
      apply N.colorable_of_rotA (h := ha2)
      have hr : (rot (n - N.a) v).val = 1 := by
        rw [rot_val (n - N.a) v (by omega)]
        split_ifs <;> omega
      refine (N.rotA ha2).k1111v ?_ ?_ ?_ (rot (n - N.a) v) hr (rot_mem_rotSet.mpr hvV) ?_
      · show N.b - N.a = 2
        omega
      · show N.b - N.a + 2 ≤ N.c - N.a
        omega
      · show N.c - N.a + 2 ≤ n - N.a
        omega
      · show ¬ ((N.c - N.a - (N.b - N.a) - 1) % 2 = 1 ∧ (n - N.a - (N.c - N.a) - 1) % 2 = 1 ∧
          (n - (n - N.a) - 1) % 2 = 1)
        omega
    · -- rotate `b` to `0`
      apply N.colorable_of_rotB (h := hb)
      have hr : (rot (n - N.b) v).val = 1 := by
        rw [rot_val (n - N.b) v (by omega)]
        split_ifs <;> omega
      refine (N.rotB hb).k1111v ?_ ?_ ?_ (rot (n - N.b) v) hr (rot_mem_rotSet.mpr hvV) ?_
      · show N.c - N.b = 2
        omega
      · show N.c - N.b + 2 ≤ n - N.b
        omega
      · show n - N.b + 2 ≤ n - N.b + N.a
        omega
      · show ¬ ((n - N.b - (N.c - N.b) - 1) % 2 = 1 ∧ (n - N.b + N.a - (n - N.b) - 1) % 2 = 1 ∧
          (n - (n - N.b + N.a) - 1) % 2 = 1)
        omega
    · -- rotate `c` to `0`
      apply N.colorable_of_rotC (h := hc)
      have hr : (rot (n - N.c) v).val = 1 := by
        rw [rot_val (n - N.c) v (by omega)]
        split_ifs <;> omega
      refine (N.rotC hc).k1111v ?_ ?_ ?_ (rot (n - N.c) v) hr (rot_mem_rotSet.mpr hvV) ?_
      · show n - N.c = 2
        omega
      · show n - N.c + 2 ≤ n - N.c + N.a
        omega
      · show n - N.c + N.a + 2 ≤ n - N.c + N.b
        omega
      · show ¬ ((n - N.c + N.a - (n - N.c) - 1) % 2 = 1 ∧ (n - N.c + N.b - (n - N.c + N.a) - 1) % 2 = 1 ∧
          (n - (n - N.c + N.b) - 1) % 2 = 1)
        omega
  · -- no element of `V` has both neighbours in `D`: `W` is regular
    push Not at hv
    have hreg : IsRegular N.swap.V.1 := by
      refine N.swap.regular_of (N.swap.iso4 ha2 hb hc) (fun w hw => ?_)
      have h' : w ∈ N.V.1 := hw
      by_contra hcon
      obtain ⟨h1, h2⟩ := not_or.mp hcon
      have e : N.swap.V.1 ∪ N.swap.W.1 = N.V.1 ∪ N.W.1 := Finset.union_comm _ _
      rw [e] at h1 h2
      exact h2 (hv w h' h1)
    exact N.colorable_of_swap (N.swap.thm11_6 hreg)

/-- Four runs of one element. -/
theorem k1111 (ha2 : 2 ≤ N.a) (hb : N.a + 2 ≤ N.b) (hc : N.b + 2 ≤ N.c) :
    ((SG n k).deleteEdges {s(N.V, N.W)}).Colorable 5 := by
  have hn := N.hn
  have hcn := N.hc
  by_cases hall : (N.a - 0 - 1) % 2 = 0 ∧ (N.b - N.a - 1) % 2 = 0 ∧ (N.c - N.b - 1) % 2 = 0 ∧
      (n - N.c - 1) % 2 = 0
  · exact N.k1111e ha2 hb hc hall.1 hall.2.1 hall.2.2.1 hall.2.2.2
  by_cases hodd : (N.a - 0 - 1) % 2 = 1 ∧ (N.b - N.a - 1) % 2 = 1 ∧ (N.c - N.b - 1) % 2 = 1 ∧
      (n - N.c - 1) % 2 = 1
  · obtain ⟨q1, hq1⟩ : ∃ x : Fin n, x.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
    have q1in : q1 ∈ N.V.1 ∪ N.W.1 := N.in_of (by omega)
    by_cases h1V : q1 ∈ N.V.1
    · exact N.k1111o ha2 hb hc hodd.1 hodd.2.1 hodd.2.2.1 hodd.2.2.2 q1 hq1 h1V
    · exact N.colorable_of_swap (N.swap.k1111o ha2 hb hc hodd.1 hodd.2.1 hodd.2.2.1 hodd.2.2.2 q1 hq1
        (N.v_or_w q1in h1V))
  · exact N.k1111t ha2 hb hc hodd (by omega)

/-- Theorem 1.3, colouring part, in the normalised setting. -/
theorem colorable : ((SG n k).deleteEdges {s(N.V, N.W)}).Colorable 5 := by
  have ha := N.ha
  have hab := N.hab
  have hbc := N.hbc
  have hcn := N.hc
  rcases Nat.lt_or_ge 1 N.a with ha2 | ha1
  · rcases Nat.lt_or_ge (N.a + 1) N.b with hb2 | hb1
    · rcases Nat.lt_or_ge (N.b + 1) N.c with hc2 | hc1
      · -- four runs of one element
        exact N.k1111 ha2 hb2 hc2
      · -- runs `{0}`, `{a}`, `{b, b+1}`: rotate `b` to `0`
        apply N.colorable_of_rotB (h := hb2)
        refine (N.rotB hb2).k211 ?_ ?_ ?_
        · show N.c - N.b = 1
          omega
        · show 3 ≤ n - N.b
          omega
        · show n - N.b + 2 ≤ n - N.b + N.a
          omega
    · rcases Nat.lt_or_ge (N.b + 1) N.c with hc2 | hc1
      · -- runs `{0}`, `{a, a+1}`, `{c}`: rotate `a` to `0`
        apply N.colorable_of_rotA (h := ha2)
        refine (N.rotA ha2).k211 ?_ ?_ ?_
        · show N.b - N.a = 1
          omega
        · show 3 ≤ N.c - N.a
          omega
        · show N.c - N.a + 2 ≤ n - N.a
          omega
      · -- runs `{0}` and `{a, a+1, a+2}`
        exact N.k31 ha2 (by omega) (by omega)
  · rcases Nat.lt_or_ge 2 N.b with hb3 | hb2
    · rcases Nat.lt_or_ge (N.b + 1) N.c with hc2 | hc1
      · exact N.k211 (by omega) hb3 hc2
      · exact N.k22 (by omega) (by omega) hb3
    · rcases Nat.lt_or_ge 3 N.c with hc4 | hc3
      · -- runs `{0, 1, 2}` and `{c}`: rotate `c` to `0`
        have hbc2 : N.b + 2 ≤ N.c := by omega
        apply N.colorable_of_rotC (h := hbc2)
        refine (N.rotC hbc2).k31 ?_ ?_ ?_
        · show 2 ≤ n - N.c
          omega
        · show n - N.c + N.a = n - N.c + 1
          omega
        · show n - N.c + N.b = n - N.c + 2
          omega
      · exact N.k4 (by omega) (by omega) (by omega)

end Norm6

/-- If `0 ∈ D` and `n - 1 ∉ D`, then `D = {0, a, b, c}` with `0 < a < b < c ≤ n - 2`. -/
theorem exists_norm6 (hn : n = 2 * k + 4) (V W : SGVert n k) (hd : Disjoint V.1 W.1)
    (h0 : ∀ x : Fin n, x.val = 0 → x ∉ V.1 ∪ W.1) (hl : ∀ x : Fin n, x.val = n - 1 → x ∈ V.1 ∪ W.1) :
    ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ c + 2 ≤ n ∧
      ∀ x : Fin n, x ∉ V.1 ∪ W.1 ↔ (x.val = 0 ∨ x.val = a ∨ x.val = b ∨ x.val = c) := by
  have hn0 : 0 < n := by omega
  obtain ⟨z, hz0⟩ : ∃ z : Fin n, z.val = 0 := ⟨⟨0, hn0⟩, rfl⟩
  have hDc : (V.1 ∪ W.1)ᶜ.card = 4 := by
    rw [Finset.card_compl, Finset.card_union_of_disjoint hd, V.2.1, W.2.1, Fintype.card_fin]
    omega
  have hz : z ∈ (V.1 ∪ W.1)ᶜ := Finset.mem_compl.mpr (h0 z hz0)
  obtain ⟨d1, d2, d3, h12, h13, h23, heq⟩ := Finset.card_eq_three.mp
    (by have := Finset.card_erase_of_mem hz; omega : ((V.1 ∪ W.1)ᶜ.erase z).card = 3)
  have hmemE : ∀ x, x ∈ (V.1 ∪ W.1)ᶜ.erase z ↔ x = d1 ∨ x = d2 ∨ x = d3 := fun x => by
    rw [heq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  have hmem : ∀ x : Fin n, x ∉ V.1 ∪ W.1 ↔ (x = z ∨ x = d1 ∨ x = d2 ∨ x = d3) := by
    intro x
    rw [← Finset.mem_compl]
    constructor
    · intro hx
      by_cases hxz : x = z
      · exact Or.inl hxz
      · exact Or.inr ((hmemE x).mp (Finset.mem_erase.mpr ⟨hxz, hx⟩))
    · rintro (h | h)
      · rw [h]
        exact hz
      · exact (Finset.mem_erase.mp ((hmemE x).mpr h)).2
  have hdz : ∀ d, (d = d1 ∨ d = d2 ∨ d = d3) → d ≠ z ∧ d ∉ V.1 ∪ W.1 := fun d hd =>
    ⟨(Finset.mem_erase.mp ((hmemE d).mpr hd)).1,
      Finset.mem_compl.mp (Finset.mem_erase.mp ((hmemE d).mpr hd)).2⟩
  have e1 := hdz d1 (Or.inl rfl)
  have e2 := hdz d2 (Or.inr (Or.inl rfl))
  have e3 := hdz d3 (Or.inr (Or.inr rfl))
  have v1 : d1.val ≠ 0 := fun h => e1.1 (Fin.ext (h.trans hz0.symm))
  have v2 : d2.val ≠ 0 := fun h => e2.1 (Fin.ext (h.trans hz0.symm))
  have v3 : d3.val ≠ 0 := fun h => e3.1 (Fin.ext (h.trans hz0.symm))
  have l1 : d1.val ≠ n - 1 := fun h => e1.2 (hl d1 h)
  have l2 : d2.val ≠ n - 1 := fun h => e2.2 (hl d2 h)
  have l3 : d3.val ≠ n - 1 := fun h => e3.2 (hl d3 h)
  have n12 : d1.val ≠ d2.val := fun h => h12 (Fin.ext h)
  have n13 : d1.val ≠ d3.val := fun h => h13 (Fin.ext h)
  have n23 : d2.val ≠ d3.val := fun h => h23 (Fin.ext h)
  have hd1 := d1.isLt
  have hd2 := d2.isLt
  have hd3 := d3.isLt
  refine ⟨min d1.val (min d2.val d3.val), d1.val + d2.val + d3.val - min d1.val (min d2.val d3.val) -
    max d1.val (max d2.val d3.val), max d1.val (max d2.val d3.val), by omega, by omega, by omega, by omega, ?_⟩
  intro x
  rw [hmem x]
  have ez : x = z ↔ x.val = 0 := by rw [Fin.ext_iff, hz0]
  rw [ez, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]
  omega

/-- Theorem 1.3, colouring part, when `n - 1 ∈ V ∪ W`: rotate the first element of `D` to `0`. -/
theorem colouring6_last (hn : n = 2 * k + 4) (hk : 3 ≤ k) (V W : SGVert n k) (hadj : (SG n k).Adj V W)
    (hint : Interlacing V.1 W.1) (hl : ∀ x : Fin n, x.val = n - 1 → x ∈ V.1 ∪ W.1) :
    ((SG n k).deleteEdges {s(V, W)}).Colorable 5 := by
  have hDne : (V.1 ∪ W.1)ᶜ.Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Finset.card_union_of_disjoint hadj.2, V.2.1, W.2.1,
      Fintype.card_fin]
    omega
  obtain ⟨c, hcD, hcmin⟩ : ∃ c : Fin n, c ∉ V.1 ∪ W.1 ∧ ∀ y : Fin n, y ∉ V.1 ∪ W.1 → c.val ≤ y.val :=
    ⟨(V.1 ∪ W.1)ᶜ.min' hDne, Finset.mem_compl.mp (Finset.min'_mem _ hDne),
      fun y hy => Finset.min'_le _ _ (Finset.mem_compl.mpr hy)⟩
  have hcn := c.isLt
  have hr : n - c.val ≤ n := Nat.sub_le n c.val
  have hrr : n - (n - c.val) = c.val := by omega
  have hmem : ∀ x : Fin n,
      x ∈ (rotV (n - c.val) V).1 ∪ (rotV (n - c.val) W).1 ↔ rot c.val x ∈ V.1 ∪ W.1 := by
    intro x
    show x ∈ rotSet (n - c.val) V.1 ∪ rotSet (n - c.val) W.1 ↔ _
    rw [Finset.mem_union, Finset.mem_union, mem_rotSet_iff hr, mem_rotSet_iff hr, hrr]
  have h0 : ∀ x : Fin n, x.val = 0 → x ∉ (rotV (n - c.val) V).1 ∪ (rotV (n - c.val) W).1 := by
    intro x hx
    rw [hmem]
    have e : rot c.val x = c := by
      apply Fin.ext
      show (x.val + c.val) % n = c.val
      rw [hx, Nat.zero_add, Nat.mod_eq_of_lt hcn]
    rw [e]
    exact hcD
  have hl' : ∀ x : Fin n, x.val = n - 1 → x ∈ (rotV (n - c.val) V).1 ∪ (rotV (n - c.val) W).1 := by
    intro x hx
    rw [hmem]
    have hxn := x.isLt
    rcases Nat.eq_zero_or_pos c.val with hc0 | hc0
    · have e : rot c.val x = x := by
        apply Fin.ext
        show (x.val + c.val) % n = x.val
        rw [hc0, Nat.add_zero, Nat.mod_eq_of_lt hxn]
      rw [e]
      exact hl x hx
    · have e : (rot c.val x).val = c.val - 1 := by
        show (x.val + c.val) % n = c.val - 1
        rw [show x.val + c.val = (c.val - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      by_contra hno
      have := hcmin _ hno
      omega
  apply colorable_of_rot (n - c.val)
  obtain ⟨a, b, c', ha, hab, hbc, hc, hD⟩ := exists_norm6 hn (rotV (n - c.val) V) (rotV (n - c.val) W)
    (rotV_adj (n - c.val) hadj).2 h0 hl'
  exact Norm6.colorable ⟨rotV (n - c.val) V, rotV (n - c.val) W, hn, hk, rotV_adj (n - c.val) hadj,
    hint.rotSet (n - c.val), a, b, c', ha, hab, hbc, hc, hD⟩

/-- Theorem 1.3, colouring part (with no named input). -/
theorem colouring6 : stmt_colouring6 := by
  intro k hk V W hadj hint
  obtain ⟨hVW, hdisj⟩ := hadj
  obtain ⟨v, hv⟩ : V.1.Nonempty := Finset.card_pos.mp (by rw [V.2.1]; omega)
  have hvn := v.isLt
  apply colorable_of_rot (2 * k + 4 - 1 - v.val)
  refine colouring6_last rfl hk _ _ (rotV_adj _ ⟨hVW, hdisj⟩) (hint.rotSet _) ?_
  intro x hx
  have e : x = rot (2 * k + 4 - 1 - v.val) v := by
    apply Fin.ext
    show x.val = (v.val + (2 * k + 4 - 1 - v.val)) % (2 * k + 4)
    rw [show v.val + (2 * k + 4 - 1 - v.val) = 2 * k + 3 by omega, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [e, Finset.mem_union]
  exact Or.inl (rot_mem_rotSet.mpr hv)

/-- Theorem 1.3 relative to the named inputs `premise_LS (2k+4) k` and `premise_ST20 (2k+4) k`. -/
theorem thm13 : stmt_thm13 := by
  intro k hk hLS hST V W hadj
  constructor
  · intro hcrit
    by_contra hni
    exact hST V W hadj hni hcrit
  · intro hint
    have hcol := colouring6 k hk V W hadj hint
    have h5 : 2 * k + 4 - 2 * k + 1 = 5 := by omega
    rw [← h5] at hcol
    exact critical_of_colorable hLS hcol

end SGCrit
