import SGCrit.SixC

/-!
# Theorem 1.3: runs `(2,1,1)`, and four runs with two odd components (Section 6 of the note)

* `k211`: runs `{0, 1}`, `{b}`, `{c}`: Lemma 5.1 if exactly one component is even (flipping it; `c` is a run of
  one element next to it), Lemma 6.1 (`k211e`, after exchanging `V` and `W` if `2 ∈ W`) if all three are even.
* `cl_A`, `cl_B`, `cl_C`: the special edges for the values of `σ` in the cases below.
* `k1111A`, `k1111B`, `k1111C`: four runs of one element, two odd components `{1} ⊆ V` and `{w} ⊆ W` (with `w` in
  the second, fourth or third arc), and two even components `Q`, `Q'`: Lemma 6.1 with the special edges obtained by
  flipping `Q`, `Q'` and both.
-/

namespace SGCrit

variable {n k : ℕ}

namespace Norm6

variable (N : Norm6 n k)

set_option maxHeartbeats 1000000 in
/-- Runs `{0, 1}`, `{b}`, `{c}`. -/
theorem k211 (ha : N.a = 1) (hb3 : 3 ≤ N.b) (hbc : N.b + 2 ≤ N.c) :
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
  have hcl : ∀ X' Y' : Finset (Fin n), IsSpecialPair k N.V.1 N.W.1 X' Y' →
      ∃ g₁ g₂ g₃ : Bool, X' = N.flip true g₁ g₂ g₃ ∧ (N.flip true g₁ g₂ g₃).card = k := by
    intro X' Y' hs
    obtain ⟨g₀, g₁, g₂, g₃, hX⟩ := N.exists_flip hs
    rw [N.flip_congr0 ha g₀ true] at hX
    exact ⟨g₁, g₂, g₃, hX, hX ▸ hs.2.2.2.1⟩
  have hW : N.W.1 = N.flip true false false false := by rw [N.flip_congr0 ha true false, N.flip_false]
  obtain ⟨db, hdb, hdbp, hdbs⟩ := pos_nbrs (n := n) (d := N.b) (by omega) (by omega)
  obtain ⟨dc, hdc, hdcp, hdcs⟩ := pos_nbrs (n := n) (d := N.c) (by omega) (by omega)
  have hdbD : db ∉ N.V.1 ∪ N.W.1 := N.isD (Or.inr (Or.inr (Or.inl hdb)))
  have hdcD : dc ∉ N.V.1 ∪ N.W.1 := N.isD (Or.inr (Or.inr (Or.inr hdc)))
  have pb1in : cycPred db ∈ N.V.1 ∪ N.W.1 := N.in_of (by omega)
  have pb2in : cycSucc db ∈ N.V.1 ∪ N.W.1 := N.in_of (by omega)
  have pc1in : cycPred dc ∈ N.V.1 ∪ N.W.1 := N.in_of (by omega)
  have pc2in : cycSucc dc ∈ N.V.1 ∪ N.W.1 := N.in_of (by omega)
  have altb := N.alt_iff hdbD pb1in pb2in
  have altc := N.alt_iff hdcD pc1in pc2in
  by_cases e1 : (N.b - N.a - 1) % 2 = 1 <;> by_cases e2 : (N.c - N.b - 1) % 2 = 1
  · -- the component `(c, n)` is even: flip it, with the colour `c`
    have ev3 := N.even3 (by omega)
    have hX : (N.flip true true true false).card = k := by
      rw [N.card_flip]
      show N.v0 + N.v1 + N.v2 + N.w3 = k
      omega
    have hXY : IsSpecialPair k N.V.1 N.W.1 (N.flip true true true false) (N.flip true false false true) := by
      have h := N.flip_special hX
      rw [show (!true) = false from rfl, show (!false) = true from rfl, N.flip_congr0 ha false true] at h
      exact h
    refine N.app51' hXY ?_ dc hdcD pc1in pc2in ?_
    · intro X' Y' hs
      obtain ⟨g₁, g₂, g₃, rfl, hcard⟩ := hcl X' Y' hs
      rw [N.card_flip] at hcard
      rw [← N.flip_true, hW]
      cases g₁ <;> cases g₂ <;> cases g₃ <;> simp at hcard <;>
        first | (exfalso; omega) | simp only [true_or, or_true]
    · rw [N.mem_flip_A2 (by omega) (by omega), N.mem_flip_A3 (by omega)]
      simp only [Bool.false_eq_true, iff_false, iff_true]
      tauto
  · -- the component `(b, c)` is even: flip it, with the colour `b`
    have ev2 := N.even2 (by omega)
    have hX : (N.flip true true false true).card = k := by
      rw [N.card_flip]
      show N.v0 + N.v1 + N.w2 + N.v3 = k
      omega
    have hXY : IsSpecialPair k N.V.1 N.W.1 (N.flip true true false true) (N.flip true false true false) := by
      have h := N.flip_special hX
      rw [show (!true) = false from rfl, show (!false) = true from rfl, N.flip_congr0 ha false true] at h
      exact h
    refine N.app51' hXY ?_ db hdbD pb1in pb2in ?_
    · intro X' Y' hs
      obtain ⟨g₁, g₂, g₃, rfl, hcard⟩ := hcl X' Y' hs
      rw [N.card_flip] at hcard
      rw [← N.flip_true, hW]
      cases g₁ <;> cases g₂ <;> cases g₃ <;> simp at hcard <;>
        first | (exfalso; omega) | simp only [true_or, or_true]
    · rw [N.mem_flip_A1 (by omega) (by omega), N.mem_flip_A2 (by omega) (by omega)]
      simp only [Bool.false_eq_true, iff_false, iff_true]
      tauto
  · -- the component `(1, b)` is even: flip it, with the colour `b`
    have ev1 := N.even1 (by omega)
    have hX : (N.flip true false true true).card = k := by
      rw [N.card_flip]
      show N.v0 + N.w1 + N.v2 + N.v3 = k
      omega
    have hXY : IsSpecialPair k N.V.1 N.W.1 (N.flip true false true true) (N.flip true true false false) := by
      have h := N.flip_special hX
      rw [show (!true) = false from rfl, show (!false) = true from rfl, N.flip_congr0 ha false true] at h
      exact h
    refine N.app51' hXY ?_ db hdbD pb1in pb2in ?_
    · intro X' Y' hs
      obtain ⟨g₁, g₂, g₃, rfl, hcard⟩ := hcl X' Y' hs
      rw [N.card_flip] at hcard
      rw [← N.flip_true, hW]
      cases g₁ <;> cases g₂ <;> cases g₃ <;> simp at hcard <;>
        first | (exfalso; omega) | simp only [true_or, or_true]
    · rw [N.mem_flip_A1 (by omega) (by omega), N.mem_flip_A2 (by omega) (by omega)]
      simp only [Bool.false_eq_true, iff_false, iff_true]
      tauto
  · -- all three components even: Lemma 6.1, after exchanging `V` and `W` if `2 ∈ W`
    obtain ⟨q2, hq2⟩ : ∃ x : Fin n, x.val = 2 := ⟨⟨2, by omega⟩, rfl⟩
    have q2in : q2 ∈ N.V.1 ∪ N.W.1 := N.in_of (by omega)
    have f1 : (N.b - N.a - 1) % 2 = 0 := by omega
    have f2 : (N.c - N.b - 1) % 2 = 0 := by omega
    have f3 : (n - N.c - 1) % 2 = 0 := by omega
    by_cases h2V : q2 ∈ N.V.1
    · exact N.k211e ha hb3 hbc f1 f2 f3 q2 hq2 h2V
    · exact N.colorable_of_swap (N.swap.k211e ha hb3 hbc f1 f2 f3 q2 hq2 (N.v_or_w q2in h2V))

/-- The special edges when `σ = (-1, +1, 0, 0)`. -/
theorem cl_A (c0 : N.v0 = N.w0 + 1) (c1 : N.w1 = N.v1 + 1) (e2 : N.v2 = N.w2) (e3 : N.v3 = N.w3)
    {X' Y' : Finset (Fin n)} (hs : IsSpecialPair k N.V.1 N.W.1 X' Y') :
    X' = N.V.1 ∨ X' = N.W.1 ∨ X' = N.flip true true false true ∨ X' = N.flip false false true false ∨
      X' = N.flip true true false false ∨ X' = N.flip false false true true ∨
      X' = N.flip false false false true ∨ X' = N.flip true true true false := by
  have cV := N.card_V
  obtain ⟨g₀, g₁, g₂, g₃, hX⟩ := N.exists_flip hs
  have hcard := hs.2.2.2.1
  rw [hX, N.card_flip] at hcard
  subst hX
  rw [← N.flip_true, ← N.flip_false]
  cases g₀ <;> cases g₁ <;> cases g₂ <;> cases g₃ <;> simp at hcard <;>
    first | (exfalso; omega) | simp only [true_or, or_true]

/-- The special edges when `σ = (-1, 0, 0, +1)`. -/
theorem cl_B (c0 : N.v0 = N.w0 + 1) (e1 : N.v1 = N.w1) (e2 : N.v2 = N.w2) (c3 : N.w3 = N.v3 + 1)
    {X' Y' : Finset (Fin n)} (hs : IsSpecialPair k N.V.1 N.W.1 X' Y') :
    X' = N.V.1 ∨ X' = N.W.1 ∨ X' = N.flip false true false false ∨ X' = N.flip true false true true ∨
      X' = N.flip false true true false ∨ X' = N.flip true false false true ∨
      X' = N.flip true true false true ∨ X' = N.flip false false true false := by
  have cV := N.card_V
  obtain ⟨g₀, g₁, g₂, g₃, hX⟩ := N.exists_flip hs
  have hcard := hs.2.2.2.1
  rw [hX, N.card_flip] at hcard
  subst hX
  rw [← N.flip_true, ← N.flip_false]
  cases g₀ <;> cases g₁ <;> cases g₂ <;> cases g₃ <;> simp at hcard <;>
    first | (exfalso; omega) | simp only [true_or, or_true]

/-- The special edges when `σ = (-1, 0, +1, 0)`. -/
theorem cl_C (c0 : N.v0 = N.w0 + 1) (e1 : N.v1 = N.w1) (c2 : N.w2 = N.v2 + 1) (e3 : N.v3 = N.w3)
    {X' Y' : Finset (Fin n)} (hs : IsSpecialPair k N.V.1 N.W.1 X' Y') :
    X' = N.V.1 ∨ X' = N.W.1 ∨ X' = N.flip false true false false ∨ X' = N.flip true false true true ∨
      X' = N.flip false true false true ∨ X' = N.flip true false true false ∨
      X' = N.flip true true true false ∨ X' = N.flip false false false true := by
  have cV := N.card_V
  obtain ⟨g₀, g₁, g₂, g₃, hX⟩ := N.exists_flip hs
  have hcard := hs.2.2.2.1
  rw [hX, N.card_flip] at hcard
  subst hX
  rw [← N.flip_true, ← N.flip_false]
  cases g₀ <;> cases g₁ <;> cases g₂ <;> cases g₃ <;> simp at hcard <;>
    first | (exfalso; omega) | simp only [true_or, or_true]

/-- Distinct patterns on a nonempty arc give distinct sets. -/
theorem d_arc0 {x : Fin n} (hx : x ∈ N.V.1 ∪ N.W.1) (h1 : 0 < x.val) (h2 : x.val < N.a)
    (g₁ g₂ g₃ h₁ h₂ h₃ : Bool) : N.flip true g₁ g₂ g₃ ≠ N.flip false h₁ h₂ h₃ :=
  N.ne_of_sel hx (by rw [(N.sel_A0 x (mem_arcSet.mpr ⟨h1, h2⟩)).2, (N.sel_A0 x (mem_arcSet.mpr ⟨h1, h2⟩)).2]; decide)

theorem d_arc1 {x : Fin n} (hx : x ∈ N.V.1 ∪ N.W.1) (h1 : N.a < x.val) (h2 : x.val < N.b)
    (g₀ g₂ g₃ h₀ h₂ h₃ : Bool) : N.flip g₀ true g₂ g₃ ≠ N.flip h₀ false h₂ h₃ :=
  N.ne_of_sel hx (by rw [(N.sel_A1 x (mem_arcSet.mpr ⟨h1, h2⟩)).2, (N.sel_A1 x (mem_arcSet.mpr ⟨h1, h2⟩)).2]; decide)

theorem d_arc2 {x : Fin n} (hx : x ∈ N.V.1 ∪ N.W.1) (h1 : N.b < x.val) (h2 : x.val < N.c)
    (g₀ g₁ g₃ h₀ h₁ h₃ : Bool) : N.flip g₀ g₁ true g₃ ≠ N.flip h₀ h₁ false h₃ :=
  N.ne_of_sel hx (by rw [(N.sel_A2 x (mem_arcSet.mpr ⟨h1, h2⟩)).2, (N.sel_A2 x (mem_arcSet.mpr ⟨h1, h2⟩)).2]; decide)

theorem d_arc3 {x : Fin n} (hx : x ∈ N.V.1 ∪ N.W.1) (h1 : N.c < x.val)
    (g₀ g₁ g₂ h₀ h₁ h₂ : Bool) : N.flip g₀ g₁ g₂ true ≠ N.flip h₀ h₁ h₂ false :=
  N.ne_of_sel hx (by rw [(N.sel_A3 x (mem_arcSet.mpr ⟨h1, x.isLt⟩)).2,
    (N.sel_A3 x (mem_arcSet.mpr ⟨h1, x.isLt⟩)).2]; decide)

set_option maxHeartbeats 1000000 in
/-- Four runs of one element, the components `{1} ⊆ V`, `{3} ⊆ W` and two even components: Lemma 6.1 with the
colours `4` (for the edges flipping `Q = (4, c)` and both even components) and `0` (for `Q' = (c, n)`). -/
theorem k1111A (ha2 : N.a = 2) (hb4 : N.b = 4) (hc6 : 6 ≤ N.c) (e2 : (N.c - N.b - 1) % 2 = 0)
    (e3 : (n - N.c - 1) % 2 = 0) (q1 : Fin n) (hq1 : q1.val = 1) (h1V : q1 ∈ N.V.1) :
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
  have csin : cycSucc dc ∈ N.V.1 ∪ N.W.1 := N.in_of (by omega)
  have hzq : cycSucc z = q1 := Fin.ext (by omega)
  have haq : cycPred da = q1 := Fin.ext (by omega)
  have hab3 : cycPred db = cycSucc da := Fin.ext (by omega)
  have ta2 : cycSucc da ∉ N.V.1 := by
    have := N.alt_iff hdaD apin asin
    rw [haq] at this
    tauto
  have tb1 : cycPred db ∉ N.V.1 := by rw [hab3]; exact ta2
  have tb2 : cycSucc db ∈ N.V.1 := by
    have := N.alt_iff hdbD bpin bsin
    tauto
  have tz : cycPred z ∉ N.V.1 := by
    have := N.alt_iff hzD zpin zsin
    rw [hzq] at this
    tauto
  have c0 := (N.odd0 (by omega) q1 (by omega)).1 h1V
  have c1 := (N.odd1 (by omega) (cycSucc da) (by omega)).2 ta2
  have ev2 := N.even2 e2
  have ev3 := N.even3 e3
  have hq1in : q1 ∈ N.V.1 ∪ N.W.1 := Finset.mem_union_left _ h1V
  have d0 := N.d_arc0 hq1in (by omega) (by omega)
  have d2 := N.d_arc2 bsin (by omega) (by omega)
  have d3 := N.d_arc3 csin (by omega)
  refine N.app61_3 (Z0 := N.flip true true false true) (Y0 := N.flip false false true false)
    (Z1 := N.flip true true false false) (Y1 := N.flip false false true true)
    (Z2 := N.flip false false false true) (Y2 := N.flip true true true false) (c := db) (c' := z)
    (N.flip_special (by rw [N.card_flip]; show N.v0 + N.v1 + N.w2 + N.v3 = k; omega))
    (N.flip_special (by rw [N.card_flip]; show N.v0 + N.v1 + N.w2 + N.w3 = k; omega))
    (N.flip_special (by rw [N.card_flip]; show N.w0 + N.w1 + N.w2 + N.v3 = k; omega))
    (d3 _ _ _ _ _ _) (d0 _ _ _ _ _ _) (d0 _ _ _ _ _ _) (d0 _ _ _ _ _ _) (d2 _ _ _ _ _ _).symm
    (d0 _ _ _ _ _ _) (d2 _ _ _ _ _ _).symm (d2 _ _ _ _ _ _).symm (d2 _ _ _ _ _ _).symm
    (fun X' Y' hs => N.cl_A c0 c1 ev2 ev3 hs) hdbD hzD ?_ ?_ ?_ ?_ ?_
  · exact ⟨by rw [N.mem_flip_A1 (by omega) (by omega)]; simp [tb1],
      by rw [N.mem_flip_A2 (by omega) (by omega)]; simp [tb2]⟩
  · exact ⟨by rw [N.mem_flip_A1 (by omega) (by omega)]; simp [tb1],
      by rw [N.mem_flip_A2 (by omega) (by omega)]; simp [tb2]⟩
  · exact ⟨by rw [N.mem_flip_A3 (by omega)]; simp [tz],
      by rw [N.mem_flip_A0 (by omega) (by omega)]; simp [hzq, h1V]⟩
  · have hx : cycSucc db ∈ N.flip false false true false ∩ N.flip true true true false :=
      Finset.mem_inter.mpr ⟨by rw [N.mem_flip_A2 (by omega) (by omega)]; simp [tb2],
        by rw [N.mem_flip_A2 (by omega) (by omega)]; simp [tb2]⟩
    have hy : cycPred z ∈ N.flip false false true false ∩ N.flip true true true false :=
      Finset.mem_inter.mpr ⟨by rw [N.mem_flip_A3 (by omega)]; simp [tz], by rw [N.mem_flip_A3 (by omega)]; simp [tz]⟩
    have h2 := card_filter_add_two (P := fun x => cycSucc x ≠ db ∧ x ≠ cycSucc db ∧ cycSucc x ≠ z ∧
      x ≠ cycSucc z) hx hy (fun h => by have := congrArg Fin.val h; omega)
      (fun h => h.2.1 rfl) (fun h => h.2.2.1 (cycSucc_cycPred z))
    have h3 : (N.flip false false true false ∩ N.flip true true true false).card = N.v2 + N.w3 := by
      rw [N.card_inter_flip]
      simp
    omega
  · have hx : cycSucc db ∈ N.flip false false true true ∩ N.flip true true true false :=
      Finset.mem_inter.mpr ⟨by rw [N.mem_flip_A2 (by omega) (by omega)]; simp [tb2],
        by rw [N.mem_flip_A2 (by omega) (by omega)]; simp [tb2]⟩
    have h2 := card_filter_add_one (P := fun x => cycSucc x ≠ db ∧ x ≠ cycSucc db ∧ cycSucc x ≠ z ∧
      x ≠ cycSucc z) hx (fun h => h.2.1 rfl)
    have h3 : (N.flip false false true true ∩ N.flip true true true false).card = N.v2 := by
      rw [N.card_inter_flip]
      simp
    omega

set_option maxHeartbeats 1000000 in
/-- Four runs of one element, the components `{1} ⊆ V`, `{n - 1} ⊆ W` and two even components: Lemma 6.1 with the
colours `2` (for the edges flipping `Q = (2, b)` and both even components) and `c = n - 2` (for `Q' = (b, c)`). -/
theorem k1111B (ha2 : N.a = 2) (hb : 4 ≤ N.b) (hc : N.b + 2 ≤ N.c) (hcn2 : N.c + 2 = n) (e1 : (N.b - N.a - 1) % 2 = 0)
    (e2 : (N.c - N.b - 1) % 2 = 0) (q1 : Fin n) (hq1 : q1.val = 1) (h1V : q1 ∈ N.V.1) :
    ((SG n k).deleteEdges {s(N.V, N.W)}).Colorable 5 := by
  have hn := N.hn
  have hk := N.hk
  have hbc := N.hbc
  have l0 := N.len0
  have l1 := N.len1
  have l2 := N.len2
  have l3 := N.len3
  have cV := N.card_V
  have cW := N.card_W
  have hn10 := N.n_ge
  obtain ⟨da, hda, hdap, hdas⟩ := pos_nbrs (n := n) (d := N.a) (by omega) (by omega)
  obtain ⟨db, hdb, hdbp, hdbs⟩ := pos_nbrs (n := n) (d := N.b) (by omega) (by omega)
  obtain ⟨dc, hdc, hdcp, hdcs⟩ := pos_nbrs (n := n) (d := N.c) (by omega) (by omega)
  have hdaD : da ∉ N.V.1 ∪ N.W.1 := N.isD (Or.inr (Or.inl hda))
  have hdbD : db ∉ N.V.1 ∪ N.W.1 := N.isD (Or.inr (Or.inr (Or.inl hdb)))
  have hdcD : dc ∉ N.V.1 ∪ N.W.1 := N.isD (Or.inr (Or.inr (Or.inr hdc)))
  have apin : cycPred da ∈ N.V.1 ∪ N.W.1 := N.in_of (by omega)
  have asin : cycSucc da ∈ N.V.1 ∪ N.W.1 := N.in_of (by omega)
  have bpin : cycPred db ∈ N.V.1 ∪ N.W.1 := N.in_of (by omega)
  have bsin : cycSucc db ∈ N.V.1 ∪ N.W.1 := N.in_of (by omega)
  have cpin : cycPred dc ∈ N.V.1 ∪ N.W.1 := N.in_of (by omega)
  have csin : cycSucc dc ∈ N.V.1 ∪ N.W.1 := N.in_of (by omega)
  have haq : cycPred da = q1 := Fin.ext (by omega)
  have ta2 : cycSucc da ∉ N.V.1 := by
    have := N.alt_iff hdaD apin asin
    rw [haq] at this
    tauto
  have tb1 : cycPred db ∈ N.V.1 := by
    have t := type_arc (V := N.V) (W := N.W) (lo := N.a) (hi := N.b) N.in1 (cycSucc da) (by omega) (cycPred db)
      (by omega) (by omega)
    have hodd : ¬ ((cycPred db).val - N.a - 1) % 2 = 0 := by omega
    tauto
  have tb2 : cycSucc db ∉ N.V.1 := by
    have := N.alt_iff hdbD bpin bsin
    tauto
  have tc1 : cycPred dc ∈ N.V.1 := by
    have t := type_arc (V := N.V) (W := N.W) (lo := N.b) (hi := N.c) N.in2 (cycSucc db) (by omega) (cycPred dc)
      (by omega) (by omega)
    have hodd : ¬ ((cycPred dc).val - N.b - 1) % 2 = 0 := by omega
    tauto
  have tc2 : cycSucc dc ∉ N.V.1 := by
    have := N.alt_iff hdcD cpin csin
    tauto
  have c0 := (N.odd0 (by omega) q1 (by omega)).1 h1V
  have ev1 := N.even1 e1
  have ev2 := N.even2 e2
  have c3 := (N.odd3 (by omega) (cycSucc dc) (by omega)).2 tc2
  have hq1in : q1 ∈ N.V.1 ∪ N.W.1 := Finset.mem_union_left _ h1V
  have d0 := N.d_arc0 hq1in (by omega) (by omega)
  have d1 := N.d_arc1 asin (by omega) (by omega)
  have d2 := N.d_arc2 bsin (by omega) (by omega)
  refine N.app61_3 (Z0 := N.flip false true false false) (Y0 := N.flip true false true true)
    (Z1 := N.flip false true true false) (Y1 := N.flip true false false true)
    (Z2 := N.flip true true false true) (Y2 := N.flip false false true false) (c := da) (c' := dc)
    (N.flip_special (by rw [N.card_flip]; show N.w0 + N.v1 + N.w2 + N.w3 = k; omega))
    (N.flip_special (by rw [N.card_flip]; show N.w0 + N.v1 + N.v2 + N.w3 = k; omega))
    (N.flip_special (by rw [N.card_flip]; show N.v0 + N.v1 + N.w2 + N.v3 = k; omega))
    (d2 _ _ _ _ _ _).symm (d0 _ _ _ _ _ _).symm (d0 _ _ _ _ _ _).symm (d0 _ _ _ _ _ _).symm (d1 _ _ _ _ _ _)
    (d0 _ _ _ _ _ _).symm (d1 _ _ _ _ _ _) (d1 _ _ _ _ _ _) (d1 _ _ _ _ _ _)
    (fun X' Y' hs => N.cl_B c0 ev1 ev2 c3 hs) hdaD hdcD ?_ ?_ ?_ ?_ ?_
  · exact ⟨by rw [haq, N.mem_flip_A0 (by omega) (by omega)]; simp [h1V],
      by rw [N.mem_flip_A1 (by omega) (by omega)]; simp [ta2]⟩
  · exact ⟨by rw [haq, N.mem_flip_A0 (by omega) (by omega)]; simp [h1V],
      by rw [N.mem_flip_A1 (by omega) (by omega)]; simp [ta2]⟩
  · exact ⟨by rw [N.mem_flip_A2 (by omega) (by omega)]; simp [tc1], by rw [N.mem_flip_A3 (by omega)]; simp [tc2]⟩
  · have hx : cycSucc da ∈ N.flip true false true true ∩ N.flip false false true false :=
      Finset.mem_inter.mpr ⟨by rw [N.mem_flip_A1 (by omega) (by omega)]; simp [ta2],
        by rw [N.mem_flip_A1 (by omega) (by omega)]; simp [ta2]⟩
    have hy : cycPred dc ∈ N.flip true false true true ∩ N.flip false false true false :=
      Finset.mem_inter.mpr ⟨by rw [N.mem_flip_A2 (by omega) (by omega)]; simp [tc1],
        by rw [N.mem_flip_A2 (by omega) (by omega)]; simp [tc1]⟩
    have h2 := card_filter_add_two (P := fun x => cycSucc x ≠ da ∧ x ≠ cycSucc da ∧ cycSucc x ≠ dc ∧
      x ≠ cycSucc dc) hx hy (fun h => by have := congrArg Fin.val h; omega)
      (fun h => h.2.1 rfl) (fun h => h.2.2.1 (cycSucc_cycPred dc))
    have h3 : (N.flip true false true true ∩ N.flip false false true false).card = N.w1 + N.v2 := by
      rw [N.card_inter_flip]
      simp
    omega
  · have hx : cycSucc da ∈ N.flip true false false true ∩ N.flip false false true false :=
      Finset.mem_inter.mpr ⟨by rw [N.mem_flip_A1 (by omega) (by omega)]; simp [ta2],
        by rw [N.mem_flip_A1 (by omega) (by omega)]; simp [ta2]⟩
    have h2 := card_filter_add_one (P := fun x => cycSucc x ≠ da ∧ x ≠ cycSucc da ∧ cycSucc x ≠ dc ∧
      x ≠ cycSucc dc) hx (fun h => h.2.1 rfl)
    have h3 : (N.flip true false false true ∩ N.flip false false true false).card = N.w1 := by
      rw [N.card_inter_flip]
      simp
    omega

set_option maxHeartbeats 1000000 in
/-- Four runs of one element, the components `{1} ⊆ V`, `{b + 1} ⊆ W` and two even components: Lemma 6.1 with the
colours `2` (for the edges flipping `Q = (2, b)` and both even components) and `c = b + 2` (for `Q' = (c, n)`). -/
theorem k1111C (ha2 : N.a = 2) (hb : 4 ≤ N.b) (hcb : N.c = N.b + 2) (e1 : (N.b - N.a - 1) % 2 = 0)
    (e3 : (n - N.c - 1) % 2 = 0) (q1 : Fin n) (hq1 : q1.val = 1) (h1V : q1 ∈ N.V.1) :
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
  obtain ⟨da, hda, hdap, hdas⟩ := pos_nbrs (n := n) (d := N.a) (by omega) (by omega)
  obtain ⟨db, hdb, hdbp, hdbs⟩ := pos_nbrs (n := n) (d := N.b) (by omega) (by omega)
  obtain ⟨dc, hdc, hdcp, hdcs⟩ := pos_nbrs (n := n) (d := N.c) (by omega) (by omega)
  have hdaD : da ∉ N.V.1 ∪ N.W.1 := N.isD (Or.inr (Or.inl hda))
  have hdbD : db ∉ N.V.1 ∪ N.W.1 := N.isD (Or.inr (Or.inr (Or.inl hdb)))
  have hdcD : dc ∉ N.V.1 ∪ N.W.1 := N.isD (Or.inr (Or.inr (Or.inr hdc)))
  have apin : cycPred da ∈ N.V.1 ∪ N.W.1 := N.in_of (by omega)
  have asin : cycSucc da ∈ N.V.1 ∪ N.W.1 := N.in_of (by omega)
  have bpin : cycPred db ∈ N.V.1 ∪ N.W.1 := N.in_of (by omega)
  have bsin : cycSucc db ∈ N.V.1 ∪ N.W.1 := N.in_of (by omega)
  have cpin : cycPred dc ∈ N.V.1 ∪ N.W.1 := N.in_of (by omega)
  have csin : cycSucc dc ∈ N.V.1 ∪ N.W.1 := N.in_of (by omega)
  have haq : cycPred da = q1 := Fin.ext (by omega)
  have hbc' : cycPred dc = cycSucc db := Fin.ext (by omega)
  have ta2 : cycSucc da ∉ N.V.1 := by
    have := N.alt_iff hdaD apin asin
    rw [haq] at this
    tauto
  have tb1 : cycPred db ∈ N.V.1 := by
    have t := type_arc (V := N.V) (W := N.W) (lo := N.a) (hi := N.b) N.in1 (cycSucc da) (by omega) (cycPred db)
      (by omega) (by omega)
    have hodd : ¬ ((cycPred db).val - N.a - 1) % 2 = 0 := by omega
    tauto
  have tb2 : cycSucc db ∉ N.V.1 := by
    have := N.alt_iff hdbD bpin bsin
    tauto
  have tc1 : cycPred dc ∉ N.V.1 := by rw [hbc']; exact tb2
  have tc2 : cycSucc dc ∈ N.V.1 := by
    have := N.alt_iff hdcD cpin csin
    tauto
  have c0 := (N.odd0 (by omega) q1 (by omega)).1 h1V
  have ev1 := N.even1 e1
  have c2 := (N.odd2 (by omega) (cycSucc db) (by omega)).2 tb2
  have ev3 := N.even3 e3
  have hq1in : q1 ∈ N.V.1 ∪ N.W.1 := Finset.mem_union_left _ h1V
  have d0 := N.d_arc0 hq1in (by omega) (by omega)
  have d1 := N.d_arc1 asin (by omega) (by omega)
  have d3 := N.d_arc3 csin (by omega)
  refine N.app61_3 (Z0 := N.flip false true false false) (Y0 := N.flip true false true true)
    (Z1 := N.flip false true false true) (Y1 := N.flip true false true false)
    (Z2 := N.flip true true true false) (Y2 := N.flip false false false true) (c := da) (c' := dc)
    (N.flip_special (by rw [N.card_flip]; show N.w0 + N.v1 + N.w2 + N.w3 = k; omega))
    (N.flip_special (by rw [N.card_flip]; show N.w0 + N.v1 + N.w2 + N.v3 = k; omega))
    (N.flip_special (by rw [N.card_flip]; show N.v0 + N.v1 + N.v2 + N.w3 = k; omega))
    (d3 _ _ _ _ _ _).symm (d0 _ _ _ _ _ _).symm (d0 _ _ _ _ _ _).symm (d0 _ _ _ _ _ _).symm (d1 _ _ _ _ _ _)
    (d0 _ _ _ _ _ _).symm (d1 _ _ _ _ _ _) (d1 _ _ _ _ _ _) (d1 _ _ _ _ _ _)
    (fun X' Y' hs => N.cl_C c0 ev1 c2 ev3 hs) hdaD hdcD ?_ ?_ ?_ ?_ ?_
  · exact ⟨by rw [haq, N.mem_flip_A0 (by omega) (by omega)]; simp [h1V],
      by rw [N.mem_flip_A1 (by omega) (by omega)]; simp [ta2]⟩
  · exact ⟨by rw [haq, N.mem_flip_A0 (by omega) (by omega)]; simp [h1V],
      by rw [N.mem_flip_A1 (by omega) (by omega)]; simp [ta2]⟩
  · exact ⟨by rw [N.mem_flip_A2 (by omega) (by omega)]; simp [tc1], by rw [N.mem_flip_A3 (by omega)]; simp [tc2]⟩
  · have hx : cycSucc da ∈ N.flip true false true true ∩ N.flip false false false true :=
      Finset.mem_inter.mpr ⟨by rw [N.mem_flip_A1 (by omega) (by omega)]; simp [ta2],
        by rw [N.mem_flip_A1 (by omega) (by omega)]; simp [ta2]⟩
    have hy : cycSucc dc ∈ N.flip true false true true ∩ N.flip false false false true :=
      Finset.mem_inter.mpr ⟨by rw [N.mem_flip_A3 (by omega)]; simp [tc2], by rw [N.mem_flip_A3 (by omega)]; simp [tc2]⟩
    have h2 := card_filter_add_two (P := fun x => cycSucc x ≠ da ∧ x ≠ cycSucc da ∧ cycSucc x ≠ dc ∧
      x ≠ cycSucc dc) hx hy (fun h => by have := congrArg Fin.val h; omega)
      (fun h => h.2.1 rfl) (fun h => h.2.2.2 rfl)
    have h3 : (N.flip true false true true ∩ N.flip false false false true).card = N.w1 + N.v3 := by
      rw [N.card_inter_flip]
      simp
    omega
  · have hx : cycSucc da ∈ N.flip true false true false ∩ N.flip false false false true :=
      Finset.mem_inter.mpr ⟨by rw [N.mem_flip_A1 (by omega) (by omega)]; simp [ta2],
        by rw [N.mem_flip_A1 (by omega) (by omega)]; simp [ta2]⟩
    have h2 := card_filter_add_one (P := fun x => cycSucc x ≠ da ∧ x ≠ cycSucc da ∧ cycSucc x ≠ dc ∧
      x ≠ cycSucc dc) hx (fun h => h.2.1 rfl)
    have h3 : (N.flip true false true false ∩ N.flip false false false true).card = N.w1 := by
      rw [N.card_inter_flip]
      simp
    omega

end Norm6

end SGCrit
