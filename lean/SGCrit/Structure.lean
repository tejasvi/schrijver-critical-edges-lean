import SGCrit.Basic

/-!
# Structure of an edge at a regular vertex (Section 2 of the note)

For an `Edge` (so `0 ∈ V`), the elements outside `V` fall into gaps of one or two elements, and `W` meets every
gap exactly once (`gapStart_surj`, by counting). Hence the gap after `v ∈ V` is `W`, `W D` or `D W`, where
`D = [n] \ (V ∪ W)` (`gap`). This gives (S1) (`D_cases`: type A or type B), (S2) (`D_succ_not_D`) and (S5)
(`W_nbrs`), and the injection `dStart` used in Claim 4.
-/

namespace SGCrit

namespace Edge

variable {n k : ℕ} (E : Edge n k)

/-- The first position `0` (the note's `1`). -/
def z : Fin n := ⟨0, E.npos⟩

theorem z_mem : E.z ∈ E.V := E.zero_mem

theorem eq_z {x : Fin n} (h : x.val = 0) : x = E.z := Fin.ext h

/-- `x` lies in `D = [n] \ (V ∪ W)`. -/
def InD (x : Fin n) : Prop := x ∉ E.V ∧ x ∉ E.W

theorem not_W_of_V {x : Fin n} (h : x ∈ E.V) : x ∉ E.W := Finset.disjoint_left.mp E.disj h

theorem not_V_of_W {x : Fin n} (h : x ∈ E.W) : x ∉ E.V := fun h' => E.not_W_of_V h' h

theorem succ_not_V {x : Fin n} (h : x ∈ E.V) : cycSucc x ∉ E.V := E.indV x h

theorem succ_not_W {x : Fin n} (h : x ∈ E.W) : cycSucc x ∉ E.W := E.indW x h

theorem val_pos_of_not_V {x : Fin n} (h : x ∉ E.V) : 0 < x.val := by
  rcases Nat.eq_zero_or_pos x.val with h0 | h0
  · rw [E.eq_z h0] at h
    exact absurd E.z_mem h
  · exact h0

theorem mem_V_or_W_or_D (x : Fin n) : x ∈ E.V ∨ x ∈ E.W ∨ E.InD x := by
  by_cases hV : x ∈ E.V
  · exact Or.inl hV
  · by_cases hW : x ∈ E.W
    · exact Or.inr (Or.inl hW)
    · exact Or.inr (Or.inr ⟨hV, hW⟩)

/-! ### Gaps -/

/-- For `w ∈ W`, the element of `V` that starts the gap of `w`. -/
def gapStart (w : Fin n) : Fin n :=
  if cycPred w ∈ E.V then cycPred w else cycPred (cycPred w)

theorem gapStart_spec (w : Fin n) :
    w = cycSucc (E.gapStart w) ∨ w = cycSucc (cycSucc (E.gapStart w)) := by
  unfold gapStart
  split_ifs
  · left
    rw [cycSucc_cycPred]
  · right
    rw [cycSucc_cycPred, cycSucc_cycPred]

theorem gapStart_mem {w : Fin n} (hw : w ∈ E.W) : E.gapStart w ∈ E.V := by
  unfold gapStart
  split_ifs with h
  · exact h
  · rcases E.reg (cycPred (cycPred w)) with h1 | h1 | h1
    · exact h1
    · rw [cycSucc_cycPred] at h1
      exact absurd h1 h
    · rw [cycSucc_cycPred, cycSucc_cycPred] at h1
      exact absurd h1 (E.not_V_of_W hw)

theorem gapStart_injOn : Set.InjOn E.gapStart (E.W : Set (Fin n)) := by
  intro a ha b hb hab
  have ha' : a ∈ E.W := ha
  have hb' : b ∈ E.W := hb
  have hspa := E.gapStart_spec a
  have hspb := E.gapStart_spec b
  rw [hab] at hspa
  generalize E.gapStart b = v at hspa hspb
  rcases hspa with rfl | rfl <;> rcases hspb with rfl | rfl
  · rfl
  · exact absurd hb' (E.succ_not_W ha')
  · exact absurd ha' (E.succ_not_W hb')
  · rfl

/-- `W` meets the gap after every `v ∈ V` (counting: `|W| = |V|` and `gapStart` is injective on `W`). -/
theorem gapStart_surj {v : Fin n} (hv : v ∈ E.V) : ∃ w ∈ E.W, E.gapStart w = v := by
  have hsub : E.W.image E.gapStart ⊆ E.V := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    exact E.gapStart_mem hw
  have hcard : E.V.card ≤ (E.W.image E.gapStart).card := by
    rw [Finset.card_image_of_injOn E.gapStart_injOn, E.cardV, E.cardW]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  rw [← heq] at hv
  exact Finset.mem_image.mp hv

/-- The gap after `v ∈ V` is `{v+1}` with `v+1 ∈ W`, or `{v+1, v+2}` with one element in `W` and one in `D`;
it is followed by an element of `V`. -/
theorem gap {v : Fin n} (hv : v ∈ E.V) :
    (cycSucc v ∈ E.W ∧ cycSucc (cycSucc v) ∈ E.V) ∨
    (cycSucc v ∈ E.W ∧ E.InD (cycSucc (cycSucc v)) ∧ cycSucc (cycSucc (cycSucc v)) ∈ E.V) ∨
    (E.InD (cycSucc v) ∧ cycSucc (cycSucc v) ∈ E.W ∧ cycSucc (cycSucc (cycSucc v)) ∈ E.V) := by
  obtain ⟨w, hw, hwv⟩ := E.gapStart_surj hv
  have h1 : cycSucc v ∉ E.V := E.succ_not_V hv
  have hsp := E.gapStart_spec w
  rw [hwv] at hsp
  rcases hsp with rfl | rfl
  · by_cases h2 : cycSucc (cycSucc v) ∈ E.V
    · exact Or.inl ⟨hw, h2⟩
    · refine Or.inr (Or.inl ⟨hw, ⟨h2, E.succ_not_W hw⟩, ?_⟩)
      rcases E.reg (cycSucc v) with h3 | h3 | h3
      · exact absurd h3 h1
      · exact absurd h3 h2
      · exact h3
  · refine Or.inr (Or.inr ⟨⟨h1, fun h => E.succ_not_W h hw⟩, hw, ?_⟩)
    rcases E.reg (cycSucc v) with h3 | h3 | h3
    · exact absurd h3 h1
    · exact absurd h3 (E.not_V_of_W hw)
    · exact h3

/-! ### Elements of `D` -/

/-- (S1): every `c ∈ D` has type A (`c - 1 ∈ W` and `c + 1 ∈ V`; then also `c - 2 ∈ V`) or type B
(`c - 1 ∈ V` and `c + 1 ∈ W`). -/
theorem D_cases {c : Fin n} (hc : E.InD c) :
    (cycPred c ∈ E.W ∧ cycSucc c ∈ E.V ∧ cycPred (cycPred c) ∈ E.V) ∨
    (cycPred c ∈ E.V ∧ cycSucc c ∈ E.W) := by
  by_cases hp : cycPred c ∈ E.V
  · refine Or.inr ⟨hp, ?_⟩
    have hg := E.gap hp
    simp only [cycSucc_cycPred] at hg
    rcases hg with h | h | h
    · exact absurd h.1 hc.2
    · exact absurd h.1 hc.2
    · exact h.2.1
  · have hpp : cycPred (cycPred c) ∈ E.V := by
      rcases E.reg (cycPred (cycPred c)) with h | h | h
      · exact h
      · rw [cycSucc_cycPred] at h
        exact absurd h hp
      · rw [cycSucc_cycPred, cycSucc_cycPred] at h
        exact absurd h hc.1
    have hg := E.gap hpp
    simp only [cycSucc_cycPred] at hg
    rcases hg with h | h | h
    · exact absurd h.2 hc.1
    · exact Or.inl ⟨h.1, h.2.2, hpp⟩
    · exact absurd h.2.1 hc.2

theorem D_succ {c : Fin n} (hc : E.InD c) : cycSucc c ∈ E.V ∨ cycSucc c ∈ E.W := by
  rcases E.D_cases hc with h | h
  · exact Or.inl h.2.1
  · exact Or.inr h.2

/-- (S2): no two elements of `D` are adjacent. -/
theorem D_succ_not_D {c : Fin n} (hc : E.InD c) : ¬ E.InD (cycSucc c) := fun h => by
  rcases E.D_succ hc with h' | h'
  · exact h.1 h'
  · exact h.2 h'

theorem typeA {c : Fin n} (hc : E.InD c) (hA : cycSucc c ∈ E.V) :
    cycPred c ∈ E.W ∧ cycPred (cycPred c) ∈ E.V := by
  rcases E.D_cases hc with h | h
  · exact ⟨h.1, h.2.2⟩
  · exact absurd h.2 (E.not_W_of_V hA)

theorem typeB {c : Fin n} (hc : E.InD c) (hB : cycSucc c ∉ E.V) :
    cycPred c ∈ E.V ∧ cycSucc c ∈ E.W := by
  rcases E.D_cases hc with h | h
  · exact absurd h.2.1 hB
  · exact h

/-- (S5): an element of `W` has at most one neighbour in `D` (its gap partner). -/
theorem W_nbrs {w : Fin n} (hw : w ∈ E.W) (h1 : E.InD (cycPred w)) : ¬ E.InD (cycSucc w) := by
  intro h2
  have hB := E.typeB h1 (by rw [cycSucc_cycPred]; exact E.not_V_of_W hw)
  have hg := E.gap hB.1
  simp only [cycSucc_cycPred] at hg
  rcases hg with h | h | h
  · exact h1.2 h.1
  · exact h1.2 h.1
  · exact h2.1 h.2.2

/-- For `c ∈ D`, the element of `V` that starts the gap of `c` (the note's `π(c)`). -/
def dStart (c : Fin n) : Fin n :=
  if cycSucc c ∈ E.V then cycPred (cycPred c) else cycPred c

theorem dStart_mem {c : Fin n} (hc : E.InD c) : E.dStart c ∈ E.V := by
  unfold dStart
  split_ifs with h
  · exact (E.typeA hc h).2
  · exact (E.typeB hc h).1

theorem dStart_spec (x : Fin n) :
    (x = cycSucc (cycSucc (E.dStart x)) ∧ cycSucc x ∈ E.V) ∨
    (x = cycSucc (E.dStart x) ∧ cycSucc x ∉ E.V) := by
  unfold dStart
  split_ifs with h
  · exact Or.inl ⟨by rw [cycSucc_cycPred, cycSucc_cycPred], h⟩
  · exact Or.inr ⟨by rw [cycSucc_cycPred], h⟩

/-- `dStart` is injective on `D` ((S2): each gap contains at most one element of `D`). -/
theorem dStart_inj {c c' : Fin n} (hc : E.InD c) (hc' : E.InD c') (h : E.dStart c = E.dStart c') :
    c = c' := by
  have h1 := E.dStart_spec c
  have h2 := E.dStart_spec c'
  rw [h] at h1
  generalize E.dStart c' = v at h1 h2
  rcases h1 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases h2 with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · rfl
  · exact absurd hc (E.D_succ_not_D hc')
  · exact absurd hc' (E.D_succ_not_D hc)
  · rfl

/-! ### Values (positions in the linear order `0 < 1 < ... < n-1`) -/

theorem D_val_pos {c : Fin n} (hc : E.InD c) : 0 < c.val := E.val_pos_of_not_V hc.1

theorem W_val_pos {w : Fin n} (hw : w ∈ E.W) : 0 < w.val := E.val_pos_of_not_V (E.not_V_of_W hw)

theorem typeA_vals {c : Fin n} (hc : E.InD c) (hA : cycSucc c ∈ E.V) :
    2 ≤ c.val ∧ (cycPred c).val = c.val - 1 ∧ (cycPred (cycPred c)).val = c.val - 2 := by
  have h0 := E.D_val_pos hc
  have h1 : (cycPred c).val = c.val - 1 := cycPred_val_of_pos h0
  have h2 := E.W_val_pos (E.typeA hc hA).1
  have h3 : (cycPred (cycPred c)).val = (cycPred c).val - 1 := cycPred_val_of_pos h2
  refine ⟨by omega, h1, by omega⟩

theorem typeB_val {c : Fin n} (hc : E.InD c) : (cycPred c).val = c.val - 1 :=
  cycPred_val_of_pos (E.D_val_pos hc)

theorem dStart_val_lt {c : Fin n} (hc : E.InD c) : (E.dStart c).val < c.val := by
  unfold dStart
  split_ifs with h
  · have := E.typeA_vals hc h
    omega
  · have := E.typeB_val hc
    have := E.D_val_pos hc
    omega

end Edge

end SGCrit
