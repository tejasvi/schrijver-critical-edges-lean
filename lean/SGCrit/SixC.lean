import SGCrit.SixB

/-!
# Theorem 1.3: four runs of one element (Section 6 of the note)

`D = {0, a, b, c}` with all four arcs nonempty. Since the arcs add up to `2k`, an even number of them have odd length.
* `k1111e`: all four arcs even: every arc has at least two positions, so `V` is regular and Theorem 1.1 applies.
* `k1111o`: all four arcs odd (with `1 ∈ V`): the values `σ = (-1, +1, -1, +1)` alternate, the special edges other
  than `{V, W}` are obtained by flipping arcs `0, 1` and arcs `1, 2`, and Lemma 6.1 applies with the colours
  `b, a` or, if the first three arcs are single positions, `0, c`.
The case of exactly two odd arcs is in `SGCrit.SixD` and `SGCrit.SixE` (`k1111t`).
-/

namespace SGCrit

variable {n k : ℕ}

/-- The values of the neighbours of a position. -/
theorem nbr_vals (x : Fin n) (hx0 : 0 < x.val) :
    (cycPred x).val = x.val - 1 ∧ ((cycSucc x).val = x.val + 1 ∨ (x.val + 1 = n ∧ (cycSucc x).val = 0)) := by
  refine ⟨cycPred_val_of_pos hx0, ?_⟩
  have := x.isLt
  by_cases h : x.val + 1 < n
  · exact Or.inl (cycSucc_val_of_lt h)
  · exact Or.inr ⟨by omega, cycSucc_val_of_eq (by omega)⟩

namespace Norm6

variable (N : Norm6 n k)

/-- With all four arcs nonempty, no two elements of `D` are consecutive. -/
theorem iso4 (ha2 : 2 ≤ N.a) (hb : N.a + 2 ≤ N.b) (hc : N.b + 2 ≤ N.c) :
    ∀ x : Fin n, x ∉ N.V.1 ∪ N.W.1 → cycSucc x ∈ N.V.1 ∪ N.W.1 := by
  intro x hx
  have hxD := (N.hD x).mp hx
  have hcn := N.hc
  have hs : (cycSucc x).val = x.val + 1 := cycSucc_val_of_lt (by omega)
  exact N.in_of (by omega)

/-- With four runs of one element: if every element of `W` has a neighbour in `V ∪ W`, then `V` is regular
(`regular_of`), and Theorem 1.1 gives the colouring. -/
theorem thm11_of (ha2 : 2 ≤ N.a) (hb : N.a + 2 ≤ N.b) (hc : N.b + 2 ≤ N.c)
    (hnoW : ∀ w : Fin n, w ∈ N.W.1 → cycPred w ∈ N.V.1 ∪ N.W.1 ∨ cycSucc w ∈ N.V.1 ∪ N.W.1) :
    ((SG n k).deleteEdges {s(N.V, N.W)}).Colorable 5 :=
  N.thm11_6 (N.regular_of (N.iso4 ha2 hb hc) hnoW)

/-- The special edges when `σ = (-1, +1, -1, +1)`. -/
theorem cl_alt (c0 : N.v0 = N.w0 + 1) (c1 : N.w1 = N.v1 + 1) (c2 : N.v2 = N.w2 + 1) (c3 : N.w3 = N.v3 + 1)
    {X' Y' : Finset (Fin n)} (hs : IsSpecialPair k N.V.1 N.W.1 X' Y') :
    X' = N.V.1 ∨ X' = N.W.1 ∨ X' = N.flip true true false false ∨ X' = N.flip false false true true ∨
      X' = N.flip false true true false ∨ X' = N.flip true false false true := by
  have cV := N.card_V
  obtain ⟨g₀, g₁, g₂, g₃, hX⟩ := N.exists_flip hs
  have hcard := hs.2.2.2.1
  rw [hX, N.card_flip] at hcard
  subst hX
  rw [← N.flip_true, ← N.flip_false]
  cases g₀ <;> cases g₁ <;> cases g₂ <;> cases g₃ <;> simp at hcard <;>
    first | (exfalso; omega) | simp only [true_or, or_true]

/-- All four arcs even. -/
theorem k1111e (ha2 : 2 ≤ N.a) (hb : N.a + 2 ≤ N.b) (hc : N.b + 2 ≤ N.c) (e0 : (N.a - 0 - 1) % 2 = 0)
    (e1 : (N.b - N.a - 1) % 2 = 0) (e2 : (N.c - N.b - 1) % 2 = 0) (e3 : (n - N.c - 1) % 2 = 0) :
    ((SG n k).deleteEdges {s(N.V, N.W)}).Colorable 5 := by
  refine N.thm11_of ha2 hb hc (fun w hw => ?_)
  have hwVW : w ∈ N.V.1 ∪ N.W.1 := Finset.mem_union_right _ hw
  have hwD := N.notD hwVW
  have hcn := N.hc
  by_contra h
  obtain ⟨h1, h2⟩ := not_or.mp h
  have g1 := (N.hD _).mp h1
  have g2 := (N.hD _).mp h2
  obtain ⟨hp, hs⟩ := nbr_vals w (by omega)
  omega

set_option maxHeartbeats 1000000 in
/-- All four arcs odd, and `1 ∈ V`. -/
theorem k1111o (ha2 : 2 ≤ N.a) (hb : N.a + 2 ≤ N.b) (hc : N.b + 2 ≤ N.c) (o0 : (N.a - 0 - 1) % 2 = 1)
    (o1 : (N.b - N.a - 1) % 2 = 1) (o2 : (N.c - N.b - 1) % 2 = 1) (o3 : (n - N.c - 1) % 2 = 1)
    (q1 : Fin n) (hq1 : q1.val = 1) (h1V : q1 ∈ N.V.1) :
    ((SG n k).deleteEdges {s(N.V, N.W)}).Colorable 5 := by
  have hn := N.hn
  have hk := N.hk
  have hcn := N.hc
  have l0 := N.len0
  have l1 := N.len1
  have l2 := N.len2
  have l3 := N.len3
  have cV := N.card_V
  have cW := N.card_W
  have hn10 := N.n_ge
  -- the positions
  obtain ⟨z, hz, hzp, hzs⟩ := pos_nbrs0 (n := n) (by omega)
  obtain ⟨da, hda, hdap, hdas⟩ := pos_nbrs (n := n) (d := N.a) (by omega) (by omega)
  obtain ⟨db, hdb, hdbp, hdbs⟩ := pos_nbrs (n := n) (d := N.b) (by omega) (by omega)
  obtain ⟨dc, hdc, hdcp, hdcs⟩ := pos_nbrs (n := n) (d := N.c) (by omega) (by omega)
  have hzD : z ∉ N.V.1 ∪ N.W.1 := N.isD (Or.inl hz)
  have hdaD : da ∉ N.V.1 ∪ N.W.1 := N.isD (Or.inr (Or.inl hda))
  have hdbD : db ∉ N.V.1 ∪ N.W.1 := N.isD (Or.inr (Or.inr (Or.inl hdb)))
  have hdcD : dc ∉ N.V.1 ∪ N.W.1 := N.isD (Or.inr (Or.inr (Or.inr hdc)))
  have zpin : cycPred z ∈ N.V.1 ∪ N.W.1 := N.in_of (by omega)
  have zsin : cycSucc z ∈ N.V.1 ∪ N.W.1 := N.in_of (by omega)
  have apin : cycPred da ∈ N.V.1 ∪ N.W.1 := N.in_of (by omega)
  have asin : cycSucc da ∈ N.V.1 ∪ N.W.1 := N.in_of (by omega)
  have bpin : cycPred db ∈ N.V.1 ∪ N.W.1 := N.in_of (by omega)
  have bsin : cycSucc db ∈ N.V.1 ∪ N.W.1 := N.in_of (by omega)
  have cpin : cycPred dc ∈ N.V.1 ∪ N.W.1 := N.in_of (by omega)
  have csin : cycSucc dc ∈ N.V.1 ∪ N.W.1 := N.in_of (by omega)
  have hzq : cycSucc z = q1 := Fin.ext (by omega)
  -- the types
  have tz : cycPred z ∉ N.V.1 := by
    have := N.alt_iff hzD zpin zsin
    rw [hzq] at this
    tauto
  have ta1 : cycPred da ∈ N.V.1 := by
    have t := type_arc (V := N.V) (W := N.W) (lo := 0) (hi := N.a) N.in0 q1 (by omega) (cycPred da) (by omega)
      (by omega)
    have hev : ((cycPred da).val - 0 - 1) % 2 = 0 := by omega
    tauto
  have ta2 : cycSucc da ∉ N.V.1 := by
    have := N.alt_iff hdaD apin asin
    tauto
  have tb1 : cycPred db ∉ N.V.1 := by
    have t := type_arc (V := N.V) (W := N.W) (lo := N.a) (hi := N.b) N.in1 (cycSucc da) (by omega) (cycPred db)
      (by omega) (by omega)
    have hev : ((cycPred db).val - N.a - 1) % 2 = 0 := by omega
    tauto
  have tb2 : cycSucc db ∈ N.V.1 := by
    have := N.alt_iff hdbD bpin bsin
    tauto
  have tc1 : cycPred dc ∈ N.V.1 := by
    have t := type_arc (V := N.V) (W := N.W) (lo := N.b) (hi := N.c) N.in2 (cycSucc db) (by omega) (cycPred dc)
      (by omega) (by omega)
    have hev : ((cycPred dc).val - N.b - 1) % 2 = 0 := by omega
    tauto
  have tc2 : cycSucc dc ∉ N.V.1 := by
    have := N.alt_iff hdcD cpin csin
    tauto
  -- the exact counts: `σ = (-1, +1, -1, +1)`
  have c0 := (N.odd0 o0 q1 (by omega)).1 h1V
  have c1 := (N.odd1 o1 (cycSucc da) (by omega)).2 ta2
  have c2 := (N.odd2 o2 (cycSucc db) (by omega)).1 tb2
  have c3 := (N.odd3 o3 (cycSucc dc) (by omega)).2 tc2
  -- the special edges
  have hcl : ∀ X' Y' : Finset (Fin n), IsSpecialPair k N.V.1 N.W.1 X' Y' →
      X' = N.V.1 ∨ X' = N.W.1 ∨ X' = N.flip true true false false ∨ X' = N.flip false false true true ∨
      X' = N.flip false true true false ∨ X' = N.flip true false false true :=
    fun X' Y' hs => N.cl_alt c0 c1 c2 c3 hs
  have hsp : ∀ g₀ g₁ g₂ g₃ : Bool, (N.flip g₀ g₁ g₂ g₃).card = k →
      IsSpecialPair k N.V.1 N.W.1 (N.flip g₀ g₁ g₂ g₃) (N.flip (!g₀) (!g₁) (!g₂) (!g₃)) :=
    fun _ _ _ _ h => N.flip_special h
  have kTTFF : (N.flip true true false false).card = k := by
    rw [N.card_flip]; show N.v0 + N.v1 + N.w2 + N.w3 = k; omega
  have kFTTF : (N.flip false true true false).card = k := by
    rw [N.card_flip]; show N.w0 + N.v1 + N.v2 + N.w3 = k; omega
  have kFFTT : (N.flip false false true true).card = k := by
    rw [N.card_flip]; show N.w0 + N.w1 + N.v2 + N.v3 = k; omega
  have kTFFT : (N.flip true false false true).card = k := by
    rw [N.card_flip]; show N.v0 + N.w1 + N.w2 + N.v3 = k; omega
  -- witnesses for distinctness
  have hq1A : 0 < q1.val ∧ q1.val < N.a := by omega
  have hq1in : q1 ∈ N.V.1 ∪ N.W.1 := Finset.mem_union_left _ h1V
  have sel0 : ∀ g₀ g₁ g₂ g₃ : Bool, N.sel g₀ g₁ g₂ g₃ q1 = g₀ := fun g₀ g₁ g₂ g₃ =>
    (N.sel_A0 q1 (mem_arcSet.mpr hq1A)).2
  have sel1 : ∀ g₀ g₁ g₂ g₃ : Bool, N.sel g₀ g₁ g₂ g₃ (cycSucc da) = g₁ := fun g₀ g₁ g₂ g₃ =>
    (N.sel_A1 (cycSucc da) (mem_arcSet.mpr ⟨by omega, by omega⟩)).2
  have d0 : ∀ g₁ g₂ g₃ h₁ h₂ h₃ : Bool, N.flip true g₁ g₂ g₃ ≠ N.flip false h₁ h₂ h₃ :=
    fun g₁ g₂ g₃ h₁ h₂ h₃ => N.ne_of_sel hq1in (by rw [sel0, sel0]; decide)
  have d1 : ∀ g₀ g₂ g₃ h₀ h₂ h₃ : Bool, N.flip g₀ true g₂ g₃ ≠ N.flip h₀ false h₂ h₃ :=
    fun g₀ g₂ g₃ h₀ h₂ h₃ => N.ne_of_sel asin (by rw [sel1, sel1]; decide)
  by_cases hL : N.a - 0 - 1 = 1 ∧ N.b - N.a - 1 = 1 ∧ N.c - N.b - 1 = 1
  · -- the colours `0` (flip arcs `0, 1`, end `flip T T F F`) and `c` (flip arcs `0, 3`, end `flip F T T F`)
    refine N.app61_2 (Z0 := N.flip false false true true) (Y0 := N.flip true true false false)
      (Z1 := N.flip true false false true) (Y1 := N.flip false true true false) (c := z) (c' := dc)
      (hsp _ _ _ _ kFFTT) (hsp _ _ _ _ kTFFT)
      (d0 _ _ _ _ _ _).symm (d1 _ _ _ _ _ _).symm (d1 _ _ _ _ _ _).symm ?_ hzD hdcD ?_ ?_ ?_
    · intro X' Y' hs
      rcases hcl X' Y' hs with h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact ⟨by rw [N.mem_flip_A3 (by omega)]; simp [tz], by rw [N.mem_flip_A0 (by omega) (by omega)]; simp [hzq, h1V]⟩
    · exact ⟨by rw [N.mem_flip_A2 (by omega) (by omega)]; simp [tc1], by rw [N.mem_flip_A3 (by omega)]; simp [tc2]⟩
    · have hx : cycPred z ∈ N.flip true true false false ∩ N.flip false true true false :=
        Finset.mem_inter.mpr ⟨by rw [N.mem_flip_A3 (by omega)]; simp [tz], by rw [N.mem_flip_A3 (by omega)]; simp [tz]⟩
      have hy : cycSucc dc ∈ N.flip true true false false ∩ N.flip false true true false :=
        Finset.mem_inter.mpr ⟨by rw [N.mem_flip_A3 (by omega)]; simp [tc2], by rw [N.mem_flip_A3 (by omega)]; simp [tc2]⟩
      have h2 := card_filter_add_two (P := fun x => cycSucc x ≠ z ∧ x ≠ cycSucc z ∧ cycSucc x ≠ dc ∧
        x ≠ cycSucc dc) hx hy (fun h => by have := congrArg Fin.val h; omega)
        (fun h => h.1 (cycSucc_cycPred z)) (fun h => h.2.2.2 rfl)
      have h3 : (N.flip true true false false ∩ N.flip false true true false).card = N.v1 + N.w3 := by
        rw [N.card_inter_flip]
        simp
      omega
  · -- the colours `b` (flip arcs `0, 1`, end `flip F F T T`) and `a` (flip arcs `1, 2`, end `flip T F F T`)
    refine N.app61_2 (Z0 := N.flip true true false false) (Y0 := N.flip false false true true)
      (Z1 := N.flip false true true false) (Y1 := N.flip true false false true) (c := db) (c' := da)
      (hsp _ _ _ _ kTTFF) (hsp _ _ _ _ kFTTF)
      (d0 _ _ _ _ _ _) (d1 _ _ _ _ _ _) (d1 _ _ _ _ _ _) ?_ hdbD hdaD ?_ ?_ ?_
    · intro X' Y' hs
      rcases hcl X' Y' hs with h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · exact ⟨by rw [N.mem_flip_A1 (by omega) (by omega)]; simp [tb1], by rw [N.mem_flip_A2 (by omega) (by omega)]; simp [tb2]⟩
    · exact ⟨by rw [N.mem_flip_A0 (by omega) (by omega)]; simp [ta1], by rw [N.mem_flip_A1 (by omega) (by omega)]; simp [ta2]⟩
    · have hx : cycPred db ∈ N.flip false false true true ∩ N.flip true false false true :=
        Finset.mem_inter.mpr ⟨by rw [N.mem_flip_A1 (by omega) (by omega)]; simp [tb1],
          by rw [N.mem_flip_A1 (by omega) (by omega)]; simp [tb1]⟩
      by_cases hl1 : N.b - N.a - 1 = 1
      · have h2 := card_filter_add_one (P := fun x => cycSucc x ≠ db ∧ x ≠ cycSucc db ∧ cycSucc x ≠ da ∧
          x ≠ cycSucc da) hx (fun h => h.1 (cycSucc_cycPred db))
        have h3 : (N.flip false false true true ∩ N.flip true false false true).card = N.w1 + N.v3 := by
          rw [N.card_inter_flip]
          simp
        omega
      · have hy : cycSucc da ∈ N.flip false false true true ∩ N.flip true false false true :=
          Finset.mem_inter.mpr ⟨by rw [N.mem_flip_A1 (by omega) (by omega)]; simp [ta2],
            by rw [N.mem_flip_A1 (by omega) (by omega)]; simp [ta2]⟩
        have h2 := card_filter_add_two (P := fun x => cycSucc x ≠ db ∧ x ≠ cycSucc db ∧ cycSucc x ≠ da ∧
          x ≠ cycSucc da) hx hy (fun h => by have := congrArg Fin.val h; omega)
          (fun h => h.1 (cycSucc_cycPred db)) (fun h => h.2.2.2 rfl)
        have h3 : (N.flip false false true true ∩ N.flip true false false true).card = N.w1 + N.v3 := by
          rw [N.card_inter_flip]
          simp
        omega

end Norm6

end SGCrit
