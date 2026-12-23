import SGCrit.SixA

/-!
# Theorem 1.3: the cases with at most three runs of `D` (Section 6 of the note)

In the normalised setting of `SGCrit.Six`, `D = {0, a, b, c}` with `n - 1 ∉ D` (the rotations that bring a
configuration to the positions below are in `SGCrit.SixTools`).
* `k4`: `D = {0, 1, 2, 3}` is one run: basic colouring (the note cites [ST20, Proposition 21]).
* `k31`: runs `{0}` and `{a, a+1, a+2}`: basic colouring if the two components are odd (the note cites
  [ST20, Proposition 21]), otherwise Lemma 5.1 with `c = 0`.
* `k22`: runs `{0, 1}` and `{b, b+1}`: basic colouring if the two components are odd (the note cites
  [ST20, Proposition 21]), otherwise Lemma 6.2 (after a rotation if the component of at least four elements is not
  the one ending at `n - 1`).
* `k211e`: runs `{0, 1}`, `{b}` and `{c}` with all three components even and `2 ∈ V`: Lemma 6.1 with the colours
  `b` (for the edges obtained by flipping `(1, b)` and `(b, c)`) and `c` (for `(c, n)`). The other cases of these
  runs are in `SGCrit.SixD` (`k211`).
-/

namespace SGCrit

variable {n k : ℕ}

theorem pos_nbrs {d : ℕ} (hd0 : 0 < d) (hd : d + 1 < n) :
    ∃ x : Fin n, x.val = d ∧ (cycPred x).val = d - 1 ∧ (cycSucc x).val = d + 1 :=
  ⟨⟨d, by omega⟩, rfl, cycPred_val_of_pos hd0, cycSucc_val_of_lt hd⟩

theorem pos_nbrs0 (hn : 2 ≤ n) : ∃ x : Fin n, x.val = 0 ∧ (cycPred x).val = n - 1 ∧ (cycSucc x).val = 1 :=
  ⟨⟨0, by omega⟩, rfl, cycPred_val_of_zero rfl, cycSucc_val_of_lt (show 0 + 1 < n by omega)⟩

namespace Norm6

variable (N : Norm6 n k)

theorem ne_of_sel {x : Fin n} (hx : x ∈ N.V.1 ∪ N.W.1) {g₀ g₁ g₂ g₃ h₀ h₁ h₂ h₃ : Bool}
    (h : N.sel g₀ g₁ g₂ g₃ x ≠ N.sel h₀ h₁ h₂ h₃ x) : N.flip g₀ g₁ g₂ g₃ ≠ N.flip h₀ h₁ h₂ h₃ :=
  fun e => h (N.flip_sel_eq hx e)

/-- One run `{0, 1, 2, 3}`. -/
theorem k4 (h1 : N.a = 1) (h2 : N.b = 2) (h3 : N.c = 3) :
    ((SG n k).deleteEdges {s(N.V, N.W)}).Colorable 5 := by
  have e1 : N.b = N.a + 1 := by omega
  have e2 : N.c = N.b + 1 := by omega
  refine N.basic6 (fun X' Y' hs => ?_)
  obtain ⟨g₀, g₁, g₂, g₃, hX⟩ := N.exists_flip hs
  rw [N.flip_congr0 h1 g₀ true, N.flip_congr1 e1 true g₁ true, N.flip_congr2 e2 true true g₂ true] at hX
  subst hX
  cases g₃
  · right
    rw [N.flip_congr0 h1 true false, N.flip_congr1 e1 false true false, N.flip_congr2 e2 false false true false,
      N.flip_false]
  · left
    exact N.flip_true

/-- Runs `{0}` and `{a, a+1, a+2}`. -/
theorem k31 (ha2 : 2 ≤ N.a) (hb : N.b = N.a + 1) (hc : N.c = N.a + 2) :
    ((SG n k).deleteEdges {s(N.V, N.W)}).Colorable 5 := by
  have hn := N.hn
  have hcn := N.hc
  have l0 := N.len0
  have l1 := N.len1
  have l2 := N.len2
  have l3 := N.len3
  have cV := N.card_V
  have cW := N.card_W
  have hb' : N.c = N.b + 1 := by omega
  have hcl : ∀ X' Y' : Finset (Fin n), IsSpecialPair k N.V.1 N.W.1 X' Y' →
      ∃ g₀ g₃ : Bool, X' = N.flip g₀ true true g₃ ∧
        (if g₀ then N.v0 else N.w0) + N.v1 + N.v2 + (if g₃ then N.v3 else N.w3) = k := by
    intro X' Y' hs
    obtain ⟨g₀, g₁, g₂, g₃, hX⟩ := N.exists_flip hs
    rw [N.flip_congr1 hb g₀ g₁ true, N.flip_congr2 hb' g₀ true g₂ true] at hX
    refine ⟨g₀, g₃, hX, ?_⟩
    have hcard := hs.2.2.2.1
    rw [hX, N.card_flip] at hcard
    exact hcard
  by_cases hodd : (N.a - 0 - 1) % 2 = 1
  · -- both components have odd size: `{V, W}` is the only special edge
    refine N.basic6 (fun X' Y' hs => ?_)
    obtain ⟨g₀, g₃, rfl, hcard⟩ := hcl X' Y' hs
    cases g₀ <;> cases g₃ <;> simp at hcard
    · right
      rw [N.flip_congr1 hb false true false, N.flip_congr2 hb' false false true false, N.flip_false]
    · exfalso
      omega
    · exfalso
      omega
    · left
      exact N.flip_true
  · -- both components have even size: Lemma 5.1, flipping `(c, n)`, with `c = 0`
    have h3 := N.even3 (by omega)
    have hX : (N.flip true true true false).card = k := by
      rw [N.card_flip]
      show N.v0 + N.v1 + N.v2 + N.w3 = k
      omega
    have hXY : IsSpecialPair k N.V.1 N.W.1 (N.flip true true true false) (N.flip false true true true) := by
      have h := N.flip_special hX
      rw [show (!true) = false from rfl, show (!false) = true from rfl,
        N.flip_congr1 hb false false true, N.flip_congr2 hb' false true false true] at h
      exact h
    obtain ⟨z, hz, hzp, hzs⟩ := pos_nbrs0 (n := n) (by have := N.n_ge; omega)
    have hzD : z ∉ N.V.1 ∪ N.W.1 := N.isD (Or.inl hz)
    have hpin : cycPred z ∈ N.V.1 ∪ N.W.1 := N.in_of (by omega)
    have hqin : cycSucc z ∈ N.V.1 ∪ N.W.1 := N.in_of (by omega)
    have halt := N.alt_iff hzD hpin hqin
    refine N.app51' hXY ?_ z hzD hpin hqin ?_
    · intro X' Y' hs
      obtain ⟨g₀, g₃, rfl, -⟩ := hcl X' Y' hs
      cases g₀ <;> cases g₃
      · right; left
        rw [N.flip_congr1 hb false true false, N.flip_congr2 hb' false false true false, N.flip_false]
      · right; right; right; rfl
      · right; right; left; rfl
      · left
        exact N.flip_true
    · rw [N.mem_flip_A3 (by omega), N.mem_flip_A0 (by omega) (by omega)]
      simp only [Bool.false_eq_true, iff_false]
      tauto

/-- Runs `{0, 1}` and `{b, b+1}`. -/
theorem k22 (ha : N.a = 1) (hc : N.c = N.b + 1) (hb3 : 3 ≤ N.b) :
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
  by_cases hodd : (N.b - N.a - 1) % 2 = 1
  · -- both components have odd size: `{V, W}` is the only special edge
    refine N.basic6 (fun X' Y' hs => ?_)
    obtain ⟨g₀, g₁, g₂, g₃, hX⟩ := N.exists_flip hs
    rw [N.flip_congr0 ha g₀ true, N.flip_congr2 hc true g₁ g₂ true] at hX
    have hcard := hs.2.2.2.1
    rw [hX, N.card_flip] at hcard
    subst hX
    cases g₁ <;> cases g₃ <;> simp at hcard
    · right
      rw [N.flip_congr0 ha true false, N.flip_congr2 hc false false true false, N.flip_false]
    · exfalso
      omega
    · exfalso
      omega
    · left
      exact N.flip_true
  · -- both components have even size: Lemma 6.2
    have hD2 : ∀ x : Fin n, x ∉ N.V.1 ∪ N.W.1 ↔ (x.val = 0 ∨ x.val = 1 ∨ x.val = N.b ∨ x.val = N.b + 1) :=
      fun x => by rw [N.hD x, ha, hc]
    by_cases hP4 : 4 ≤ n - N.b - 2
    · exact lemma62_gen N.hn N.V N.W N.b N.hadj N.inter hD2 hb3 (by omega) (by omega) hP4
    · have hab2 : N.a + 2 ≤ N.b := by omega
      apply N.colorable_of_rotB (h := hab2)
      have hD3 : ∀ x : Fin n, x ∉ (N.rotB hab2).V.1 ∪ (N.rotB hab2).W.1 ↔
          (x.val = 0 ∨ x.val = 1 ∨ x.val = n - N.b ∨ x.val = n - N.b + 1) := fun x => by
        rw [(N.rotB hab2).hD x]
        show (x.val = 0 ∨ x.val = N.c - N.b ∨ x.val = n - N.b ∨ x.val = n - N.b + N.a) ↔ _
        omega
      exact lemma62_gen N.hn (N.rotB hab2).V (N.rotB hab2).W (n - N.b) (N.rotB hab2).hadj (N.rotB hab2).inter
        hD3 (by omega) (by omega) (by omega) (by omega)

/-- Runs `{0, 1}`, `{b}`, `{c}`, all three components even, and `2 ∈ V`: Lemma 6.1. -/
theorem k211e (ha : N.a = 1) (hb3 : 3 ≤ N.b) (hbc : N.b + 2 ≤ N.c) (e1 : (N.b - N.a - 1) % 2 = 0)
    (e2 : (N.c - N.b - 1) % 2 = 0) (e3 : (n - N.c - 1) % 2 = 0) (q2 : Fin n) (hq2 : q2.val = 2)
    (h2V : q2 ∈ N.V.1) : ((SG n k).deleteEdges {s(N.V, N.W)}).Colorable 5 := by
  have hn := N.hn
  have hk := N.hk
  have hcn := N.hc
  have l0 := N.len0
  have l1 := N.len1
  have l2 := N.len2
  have l3 := N.len3
  have cV := N.card_V
  have cW := N.card_W
  have ev1 := N.even1 e1
  have ev2 := N.even2 e2
  have ev3 := N.even3 e3
  have hcl : ∀ X' Y' : Finset (Fin n), IsSpecialPair k N.V.1 N.W.1 X' Y' →
      ∃ g₁ g₂ g₃ : Bool, X' = N.flip true g₁ g₂ g₃ := by
    intro X' Y' hs
    obtain ⟨g₀, g₁, g₂, g₃, hX⟩ := N.exists_flip hs
    rw [N.flip_congr0 ha g₀ true] at hX
    exact ⟨g₁, g₂, g₃, hX⟩
  -- every pattern gives a special edge
  have hsp : ∀ g₁ g₂ g₃ : Bool, IsSpecialPair k N.V.1 N.W.1 (N.flip true g₁ g₂ g₃) (N.flip true (!g₁) (!g₂) (!g₃)) := by
    intro g₁ g₂ g₃
    have hX : (N.flip true g₁ g₂ g₃).card = k := by
      rw [N.card_flip]
      cases g₁ <;> cases g₂ <;> cases g₃ <;> simp <;> omega
    have h := N.flip_special hX
    rw [N.flip_congr0 ha (!true) true] at h
    exact h
  -- the positions next to `b` and `c`
  obtain ⟨db, hdb, hdbp, hdbs⟩ := pos_nbrs (n := n) (d := N.b) (by omega) (by omega)
  obtain ⟨dc, hdc, hdcp, hdcs⟩ := pos_nbrs (n := n) (d := N.c) (by omega) (by omega)
  have hdbD : db ∉ N.V.1 ∪ N.W.1 := N.isD (Or.inr (Or.inr (Or.inl hdb)))
  have hdcD : dc ∉ N.V.1 ∪ N.W.1 := N.isD (Or.inr (Or.inr (Or.inr hdc)))
  have pb1in : cycPred db ∈ N.V.1 ∪ N.W.1 := N.in_of (by omega)
  have pb2in : cycSucc db ∈ N.V.1 ∪ N.W.1 := N.in_of (by omega)
  have pc1in : cycPred dc ∈ N.V.1 ∪ N.W.1 := N.in_of (by omega)
  have pc2in : cycSucc dc ∈ N.V.1 ∪ N.W.1 := N.in_of (by omega)
  have q2in : q2 ∈ N.V.1 ∪ N.W.1 := N.in_of (by omega)
  -- the types: `b - 1 ∈ W`, `b + 1 ∈ V`, `c - 1 ∈ W`, `c + 1 ∈ V`
  have pb1V : cycPred db ∉ N.V.1 := by
    have t := type_arc (V := N.V) (W := N.W) (lo := N.a) (hi := N.b) N.in1 q2 (by omega) (cycPred db)
      (by omega) (by omega)
    have hodd : ¬ ((cycPred db).val - N.a - 1) % 2 = 0 := by omega
    tauto
  have pb2V : cycSucc db ∈ N.V.1 := by
    have := N.alt_iff hdbD pb1in pb2in
    tauto
  have pc1V : cycPred dc ∉ N.V.1 := by
    have t := type_arc (V := N.V) (W := N.W) (lo := N.b) (hi := N.c) N.in2 (cycSucc db) (by omega) (cycPred dc)
      (by omega) (by omega)
    have hodd : ¬ ((cycPred dc).val - N.b - 1) % 2 = 0 := by omega
    tauto
  have pc2V : cycSucc dc ∈ N.V.1 := by
    have := N.alt_iff hdcD pc1in pc2in
    tauto
  have pb1W : cycPred db ∈ N.W.1 := N.v_or_w pb1in pb1V
  have pc1W : cycPred dc ∈ N.W.1 := N.v_or_w pc1in pc1V
  -- the witnesses for distinctness
  have hq2A : q2 ∈ N.A1 := mem_arcSet.mpr ⟨by omega, by omega⟩
  have hb2A : cycSucc db ∈ N.A2 := mem_arcSet.mpr ⟨by omega, by omega⟩
  have hc2A : cycSucc dc ∈ N.A3 := mem_arcSet.mpr ⟨by omega, (cycSucc dc).isLt⟩
  have dZY : ∀ g₂ g₃ h₂ h₃ : Bool, N.flip true true g₂ g₃ ≠ N.flip true false h₂ h₃ := fun g₂ g₃ h₂ h₃ =>
    N.ne_of_sel q2in (by rw [(N.sel_A1 q2 hq2A).2, (N.sel_A1 q2 hq2A).2]; decide)
  refine N.app61_3 (Z0 := N.flip true true false false) (Y0 := N.flip true false true true)
    (Z1 := N.flip true true false true) (Y1 := N.flip true false true false)
    (Z2 := N.flip true true true false) (Y2 := N.flip true false false true) (c := db) (c' := dc)
    (hsp true false false) (hsp true false true) (hsp true true false)
    (N.ne_of_sel pc2in (by rw [(N.sel_A3 _ hc2A).2, (N.sel_A3 _ hc2A).2]; decide))
    (N.ne_of_sel pb2in (by rw [(N.sel_A2 _ hb2A).2, (N.sel_A2 _ hb2A).2]; decide))
    (N.ne_of_sel pb2in (by rw [(N.sel_A2 _ hb2A).2, (N.sel_A2 _ hb2A).2]; decide))
    (dZY _ _ _ _) (dZY _ _ _ _) (dZY _ _ _ _) (dZY _ _ _ _) (dZY _ _ _ _) (dZY _ _ _ _) ?_ hdbD hdcD ?_ ?_ ?_ ?_ ?_
  · intro X' Y' hs
    obtain ⟨g₁, g₂, g₃, rfl⟩ := hcl X' Y' hs
    cases g₁ <;> cases g₂ <;> cases g₃
    · right; left
      rw [N.flip_congr0 ha true false, N.flip_false]
    · right; right; right; right; right; right; right; rfl
    · right; right; right; right; right; left; rfl
    · right; right; right; left; rfl
    · right; right; left; rfl
    · right; right; right; right; left; rfl
    · right; right; right; right; right; right; left; rfl
    · left
      exact N.flip_true
  · refine ⟨?_, ?_⟩
    · rw [N.mem_flip_A1 (by omega) (by omega)]
      simp [pb1V]
    · rw [N.mem_flip_A2 (by omega) (by omega)]
      simp [pb2V]
  · refine ⟨?_, ?_⟩
    · rw [N.mem_flip_A1 (by omega) (by omega)]
      simp [pb1V]
    · rw [N.mem_flip_A2 (by omega) (by omega)]
      simp [pb2V]
  · refine ⟨?_, ?_⟩
    · rw [N.mem_flip_A2 (by omega) (by omega)]
      simp [pc1V]
    · rw [N.mem_flip_A3 (by omega)]
      simp [pc2V]
  · -- `Y₀ ∩ Y₂` has `v₀ + w₁ + v₃` elements, among them `b - 1` and `c + 1`
    have hb1 : cycPred db ∈ N.flip true false true true ∩ N.flip true false false true :=
      Finset.mem_inter.mpr ⟨by rw [N.mem_flip_A1 (by omega) (by omega)]; simp [pb1V],
        by rw [N.mem_flip_A1 (by omega) (by omega)]; simp [pb1V]⟩
    have hc1 : cycSucc dc ∈ N.flip true false true true ∩ N.flip true false false true :=
      Finset.mem_inter.mpr ⟨by rw [N.mem_flip_A3 (by omega)]; simp [pc2V],
        by rw [N.mem_flip_A3 (by omega)]; simp [pc2V]⟩
    have h2 := card_filter_add_two (P := fun x => cycSucc x ≠ db ∧ x ≠ cycSucc db ∧ cycSucc x ≠ dc ∧
      x ≠ cycSucc dc) hb1 hc1 (fun h => by have := congrArg Fin.val h; omega)
      (fun h => h.1 (cycSucc_cycPred db)) (fun h => h.2.2.2 rfl)
    have h3 : (N.flip true false true true ∩ N.flip true false false true).card = N.v0 + N.w1 + N.v3 := by
      rw [N.card_inter_flip]
      simp
    omega
  · -- `Y₁ ∩ Y₂` has `v₀ + w₁` elements, among them `b - 1`
    have hb1 : cycPred db ∈ N.flip true false true false ∩ N.flip true false false true :=
      Finset.mem_inter.mpr ⟨by rw [N.mem_flip_A1 (by omega) (by omega)]; simp [pb1V],
        by rw [N.mem_flip_A1 (by omega) (by omega)]; simp [pb1V]⟩
    have h2 := card_filter_add_one (P := fun x => cycSucc x ≠ db ∧ x ≠ cycSucc db ∧ cycSucc x ≠ dc ∧
      x ≠ cycSucc dc) hb1 (fun h => h.1 (cycSucc_cycPred db))
    have h3 : (N.flip true false true false ∩ N.flip true false false true).card = N.v0 + N.w1 := by
      rw [N.card_inter_flip]
      simp
    omega

end Norm6

end SGCrit
