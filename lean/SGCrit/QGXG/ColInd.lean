import SGCrit.QGXG.Col

/-!
# Section 9: a colouring of `XG(n,k)` without an edge, the induction

The labels `lab₁`, `lab₂` for the case `n ∈ A`, `n - 1 ∈ B`, `1 ∉ B`, `k ≥ 2` of `SGCrit.QGXG.Col`, their properties (the
hypotheses of `col_label`), and the induction (`exists_col`): for `k ≥ 1` and every edge `AB` of `XG(n,k)` there is a proper
colouring of `XG(n,k) - AB` with the colours `0, …, n - 2k` (Proposition 9.13 of version 6 of the note).

In both cases `ℓ` is the largest element of `core(A) ∪ core(B)`, and `n = m + 2`. The label of a set `X` is `max core(X)`,
except for some sets whose core is `core(A)` or `core(B)`; their label depends on the element `xt X` outside the core:

* `lab₁`, for `ℓ ∈ A`: `core(A) ∪ {1}` and `core(A) ∪ {n - 1}` get `n - 1`, and `core(A) ∪ {x}`, `core(B) ∪ {x}` with
  `ℓ < x ≤ n - 2` get `x`;
* `lab₂`, for `ℓ ∈ B` (then `ℓ ≤ n - 3`): `core(B) ∪ {1}` and `core(B) ∪ {n - 2}` get `n - 2`, `core(A) ∪ {n - 1}` and
  `core(A) ∪ {n - 2}` get `n - 1`, and `core(A) ∪ {x}`, `core(B) ∪ {x}` with `ℓ < x ≤ n - 3` get `x`.
-/

namespace SGCrit.QGXG

/-- The label in the case `ℓ ∈ A` (`a = core(A)`, `b = core(B)`, `n = m + 2`). -/
def lab₁ (m ℓ : ℕ) (a b X : Finset ℕ) : ℕ :=
  if core X = a ∧ (xt X = 1 ∨ xt X = m + 1) then m + 1
  else if (core X = a ∨ core X = b) ∧ ℓ < xt X ∧ xt X ≤ m then xt X
  else (core X).sup id

/-- The label in the case `ℓ ∈ B` (`a = core(A)`, `b = core(B)`, `n = m + 2`). -/
def lab₂ (m ℓ : ℕ) (a b X : Finset ℕ) : ℕ :=
  if core X = b ∧ (xt X = 1 ∨ xt X = m) then m
  else if core X = a ∧ (xt X = m + 1 ∨ xt X = m) then m + 1
  else if (core X = a ∨ core X = b) ∧ ℓ < xt X ∧ xt X < m then xt X
  else (core X).sup id

/-- `max core(X)` lies in the core. -/
theorem sup_core_mem {X : Finset ℕ} (h : (core X).Nonempty) : (core X).sup id ∈ core X := by
  obtain ⟨z, hz, he⟩ := Finset.exists_mem_eq_sup _ h id
  rw [he]
  exact hz

/-- For an element `z` of the core, `X` contains `1` or an element larger than `z`. -/
theorem beyond {n k : ℕ} {X : Finset ℕ} (hX : IsV n k X) (hk : 1 ≤ k) {z : ℕ} (hz : z ∈ core X) :
    1 ∈ X ∨ ∃ w ∈ X, z < w := by
  rcases xt_cases X with ⟨h, -⟩ | ⟨-, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨xt X, xt_mem (hX.nonempty hk), h z hz⟩

theorem sup_core_le {n k : ℕ} {X : Finset ℕ} (hX : IsV (n + 1) k X) : (core X).sup id ≤ n :=
  Finset.sup_le (fun z hz => by
    have := core_range hX z hz
    show z ≤ n
    omega)

/-- In a pair with `n ∈ X`, `n - 1 ∈ Y` and `1 ∉ Y`, the element of `Y` outside its core is `n - 1` (`n = m + 2`). -/
theorem xt_second {m k : ℕ} (hk : 1 ≤ k) {X Y : Finset ℕ} (h : IsPair (m + 2) k X Y) (hnX : m + 2 ∈ X)
    (hmY : m + 1 ∈ Y) (h1Y : 1 ∉ Y) : xt Y = m + 1 := by
  rcases xt_cases Y with ⟨h1, -⟩ | ⟨-, h1⟩
  · exact absurd h1 h1Y
  · have h2 := xt_mem (h.2.1.nonempty hk)
    have h3 := (h.2.1.1 _ h2).2
    have h4 : xt Y ≠ m + 2 := fun e => Finset.disjoint_left.mp h.2.2 hnX (e ▸ h2)
    by_contra hne
    have h5 : m + 1 ∈ core Y := by
      rw [core_eq_erase]
      exact Finset.mem_erase.mpr ⟨fun e => hne e.symm, hmY⟩
    have := h1 _ h5
    omega

/-! ### The case `ℓ ∈ A` -/

theorem lab₁_cases (m ℓ : ℕ) (a b X : Finset ℕ) :
    (core X = a ∧ (xt X = 1 ∨ xt X = m + 1) ∧ lab₁ m ℓ a b X = m + 1) ∨
    ((core X = a ∨ core X = b) ∧ ℓ < xt X ∧ xt X ≤ m ∧ lab₁ m ℓ a b X = xt X) ∨
    (¬ (core X = a ∧ (xt X = 1 ∨ xt X = m + 1)) ∧ ¬ ((core X = a ∨ core X = b) ∧ ℓ < xt X ∧ xt X ≤ m) ∧
      lab₁ m ℓ a b X = (core X).sup id) := by
  unfold lab₁
  by_cases h1 : core X = a ∧ (xt X = 1 ∨ xt X = m + 1)
  · exact Or.inl ⟨h1.1, h1.2, ite_eq_left h1⟩
  · by_cases h2 : (core X = a ∨ core X = b) ∧ ℓ < xt X ∧ xt X ≤ m
    · exact Or.inr (Or.inl ⟨h2.1, h2.2.1, h2.2.2, by rw [ite_eq_right h1, ite_eq_left h2]⟩)
    · exact Or.inr (Or.inr ⟨h1, h2, by rw [ite_eq_right h1, ite_eq_right h2]⟩)

/-- A vertex that is not one of the two special sets contains its label. -/
theorem lab₁_mem {m k : ℕ} (hk : 2 ≤ k) (ℓ : ℕ) (a b : Finset ℕ) {X : Finset ℕ} (hX : IsV (m + 2) k X) :
    (core X = a ∧ (xt X = 1 ∨ xt X = m + 1) ∧ lab₁ m ℓ a b X = m + 1) ∨
    (lab₁ m ℓ a b X ∈ X ∧ (lab₁ m ℓ a b X ≤ m ∨ 1 ∈ X ∨ ∃ w ∈ X, lab₁ m ℓ a b X < w)) := by
  rcases lab₁_cases m ℓ a b X with h | ⟨-, -, h2, h3⟩ | ⟨-, -, h3⟩
  · exact Or.inl h
  · refine Or.inr ⟨?_, Or.inl ?_⟩
    · rw [h3]
      exact xt_mem (hX.nonempty (by omega))
    · rw [h3]
      exact h2
  · have h4 := sup_core_mem (core_nonempty hX hk)
    rw [h3]
    exact Or.inr ⟨core_subset X h4, Or.inr (beyond hX (by omega) h4)⟩

/-- The two ends of an edge have different labels. -/
theorem lab₁_sep {m k ℓ : ℕ} (hk : 2 ≤ k) {a b X Y : Finset ℕ} (ha : a.Nonempty) (h : AlmostInter (m + 2) k X Y)
    (he : lab₁ m ℓ a b X = lab₁ m ℓ a b Y) : False := by
  have hd := h.1.2.2
  -- one end is one of the two special sets, the other one is not
  have mixed : ∀ {X Y : Finset ℕ}, IsPair (m + 2) k X Y → (xt X = 1 ∨ xt X = m + 1) → m + 1 ∈ Y →
      (m + 1 ≤ m ∨ 1 ∈ Y ∨ ∃ w ∈ Y, m + 1 < w) → False := by
    intro X Y h h1 h2 h3
    have h4 := xt_mem (h.1.nonempty (by omega : 1 ≤ k))
    rcases h1 with h1 | h1
    · rcases h3 with h3 | h3 | ⟨w, hw, h3⟩
      · omega
      · exact Finset.disjoint_left.mp h.2.2 (h1 ▸ h4) h3
      · have h5 := (h.2.1.1 w hw).2
        have h6 : w = m + 1 + 1 := by omega
        exact h.2.1.2.2.1 _ h2 (h6 ▸ hw)
    · exact Finset.disjoint_left.mp h.2.2 (h1 ▸ h4) h2
  rcases lab₁_mem hk ℓ a b h.1.1 with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ <;>
    rcases lab₁_mem hk ℓ a b h.1.2.1 with ⟨h4, h5, h6⟩ | ⟨h4, h5⟩
  · obtain ⟨z, hz⟩ := ha
    have hzX : z ∈ core X := by
      rw [h1]
      exact hz
    have hzY : z ∈ core Y := by
      rw [h4]
      exact hz
    exact Finset.disjoint_left.mp hd (core_subset X hzX) (core_subset Y hzY)
  · rw [← he, h3] at h4 h5
    exact mixed h.1 h2 h4 h5
  · rw [he, h6] at h1 h2
    exact mixed h.1.symm h5 h1 h2
  · rw [← he] at h4
    exact Finset.disjoint_left.mp hd h1 h4

/-- The only edge between sets with the cores `a`, `b` and labels at most `ℓ` is `(a ∪ {n}, b ∪ {n - 1})`. -/
theorem lab₁_old {m k ℓ : ℕ} (hk : 2 ≤ k) (hℓm : ℓ ≤ m) {a b X Y : Finset ℕ} (hℓ : ℓ ∈ a) (hb : ∀ z ∈ b, z ≤ ℓ)
    (h : AlmostInter (m + 2) k X Y) (hX : lab₁ m ℓ a b X ≤ ℓ) (hY : lab₁ m ℓ a b Y ≤ ℓ) (hXa : core X = a)
    (hYb : core Y = b) : X = insert (m + 2) a ∧ Y = insert (m + 1) b := by
  have hVX := h.1.1
  have hVY := h.1.2.1
  have hxX := xt_mem (hVX.nonempty (by omega))
  have hxY := xt_mem (hVY.nonempty (by omega))
  have hx : xt X = m + 2 := by
    rcases lab₁_cases m ℓ a b X with ⟨-, -, h1⟩ | ⟨-, h1, -, h2⟩ | ⟨h1, h2, -⟩
    · omega
    · omega
    · rcases xt_cases X with ⟨-, h3⟩ | ⟨-, h3⟩
      · exact absurd ⟨hXa, Or.inl h3⟩ h1
      · have h4 := h3 ℓ (hXa ▸ hℓ)
        have h5 : ¬ xt X ≤ m := fun h6 => h2 ⟨Or.inl hXa, h4, h6⟩
        have h6 : xt X ≠ m + 1 := fun h7 => h1 ⟨hXa, Or.inr h7⟩
        have h7 := (hVX.1 _ hxX).2
        omega
  have eX : X = insert (m + 2) a := by
    rw [← hXa, ← hx]
    exact (insert_xt (hVX.nonempty (by omega))).symm
  have hℓX : ℓ ∈ X := core_subset X (hXa ▸ hℓ)
  have hnX : m + 2 ∈ X := hx ▸ hxX
  have hy : xt Y = m + 1 := by
    have h1 : ¬ (ℓ < xt Y ∧ xt Y ≤ m) := by
      rcases lab₁_cases m ℓ a b Y with ⟨-, -, h1⟩ | ⟨-, h1, -, h2⟩ | ⟨-, h2, -⟩
      · omega
      · omega
      · exact fun h3 => h2 ⟨Or.inr hYb, h3⟩
    have h2 := (hVY.1 _ hxY).2
    have h3 : xt Y ≠ m + 2 := fun e => Finset.disjoint_left.mp h.1.2.2 hnX (e ▸ hxY)
    by_cases h4 : ℓ < xt Y
    · have h5 : ¬ xt Y ≤ m := fun h6 => h1 ⟨h4, h6⟩
      omega
    · exfalso
      refine no_two_above h hℓX hnX (by omega) (fun y hy => ?_)
      have h5 : y ≤ ℓ := by
        rw [← insert_xt (hVY.nonempty (by omega : 1 ≤ k)), hYb] at hy
        rcases Finset.mem_insert.mp hy with rfl | h6
        · omega
        · exact hb y h6
      have h6 : y ≠ ℓ := fun e => Finset.disjoint_left.mp h.1.2.2 hℓX (e ▸ hy)
      omega
  refine ⟨eX, ?_⟩
  rw [← hYb, ← hy]
  exact (insert_xt (hVY.nonempty (by omega))).symm

/-! ### The case `ℓ ∈ B` -/

theorem lab₂_cases (m ℓ : ℕ) (a b X : Finset ℕ) :
    (core X = b ∧ (xt X = 1 ∨ xt X = m) ∧ lab₂ m ℓ a b X = m) ∨
    (core X = a ∧ (xt X = m + 1 ∨ xt X = m) ∧ lab₂ m ℓ a b X = m + 1) ∨
    ((core X = a ∨ core X = b) ∧ ℓ < xt X ∧ xt X < m ∧ lab₂ m ℓ a b X = xt X) ∨
    (¬ (core X = b ∧ (xt X = 1 ∨ xt X = m)) ∧ ¬ (core X = a ∧ (xt X = m + 1 ∨ xt X = m)) ∧
      ¬ ((core X = a ∨ core X = b) ∧ ℓ < xt X ∧ xt X < m) ∧ lab₂ m ℓ a b X = (core X).sup id) := by
  unfold lab₂
  by_cases h1 : core X = b ∧ (xt X = 1 ∨ xt X = m)
  · exact Or.inl ⟨h1.1, h1.2, ite_eq_left h1⟩
  · by_cases h2 : core X = a ∧ (xt X = m + 1 ∨ xt X = m)
    · exact Or.inr (Or.inl ⟨h2.1, h2.2, by rw [ite_eq_right h1, ite_eq_left h2]⟩)
    · by_cases h3 : (core X = a ∨ core X = b) ∧ ℓ < xt X ∧ xt X < m
      · exact Or.inr (Or.inr (Or.inl ⟨h3.1, h3.2.1, h3.2.2, by
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, by rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]⟩))

/-- A vertex that is not one of the four special sets contains its label. -/
theorem lab₂_mem {m k : ℕ} (hk : 2 ≤ k) (ℓ : ℕ) (a b : Finset ℕ) {X : Finset ℕ} (hX : IsV (m + 2) k X) :
    (core X = b ∧ (xt X = 1 ∨ xt X = m) ∧ lab₂ m ℓ a b X = m) ∨
    (core X = a ∧ (xt X = m + 1 ∨ xt X = m) ∧ lab₂ m ℓ a b X = m + 1) ∨
    (lab₂ m ℓ a b X ∈ X ∧ (lab₂ m ℓ a b X < m ∨ 1 ∈ X ∨ ∃ w ∈ X, lab₂ m ℓ a b X < w)) := by
  rcases lab₂_cases m ℓ a b X with h | h | ⟨-, -, h2, h3⟩ | ⟨-, -, -, h3⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ⟨?_, Or.inl ?_⟩)
    · rw [h3]
      exact xt_mem (hX.nonempty (by omega))
    · rw [h3]
      exact h2
  · have h4 := sup_core_mem (core_nonempty hX hk)
    rw [h3]
    exact Or.inr (Or.inr ⟨core_subset X h4, Or.inr (beyond hX (by omega) h4)⟩)

/-- The two ends of an edge have different labels. -/
theorem lab₂_sep {m k ℓ : ℕ} (hk : 2 ≤ k) (hm : 2 * k ≤ m + 1) (hℓm : ℓ < m) {a b X Y : Finset ℕ} (ha : a.Nonempty)
    (hb : b.Nonempty) (hal : ∀ z ∈ a, z ≤ ℓ) (hbl : ∀ z ∈ b, z ≤ ℓ) (h : AlmostInter (m + 2) k X Y)
    (he : lab₂ m ℓ a b X = lab₂ m ℓ a b Y) : False := by
  have hd := h.1.2.2
  -- `X` has the core `b` and the label `n - 2`, and `Y` contains `n - 2`
  have mixed₁ : ∀ {X Y : Finset ℕ}, AlmostInter (m + 2) k X Y → core X = b → (xt X = 1 ∨ xt X = m) → m ∈ Y →
      (m < m ∨ 1 ∈ Y ∨ ∃ w ∈ Y, m < w) → False := by
    intro X Y h h0 h1 h2 h3
    have h4 := xt_mem (h.1.1.nonempty (by omega : 1 ≤ k))
    rcases h1 with h1 | h1
    · rcases h3 with h3 | h3 | ⟨w, hw, h3⟩
      · omega
      · exact Finset.disjoint_left.mp h.1.2.2 (h1 ▸ h4) h3
      · have h5 := (h.1.2.1.1 w hw).2
        have h6 : w ≠ m + 1 := fun e => h.1.2.1.2.2.1 _ h2 (e ▸ hw)
        have h7 : w = m + 1 + 1 := by omega
        have h8 : m + 1 ∉ X := by
          rw [← insert_xt (h.1.1.nonempty (by omega : 1 ≤ k)), h0, h1]
          intro h9
          rcases Finset.mem_insert.mp h9 with h10 | h10
          · omega
          · have := hbl _ h10
            omega
        have h9 := (clone_inv (m := m + 1) (by omega) hm (almostInter_symm h) (h7 ▸ hw) h8).1.1.1
        exact h9.2.2.1 m (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by omega, h2⟩)) (Finset.mem_insert_self _ _)
    · exact Finset.disjoint_left.mp h.1.2.2 (h1 ▸ h4) h2
  -- `X` has the core `a` and the label `n - 1`, and `Y` contains `n - 1`
  have mixed₂ : ∀ {X Y : Finset ℕ}, AlmostInter (m + 2) k X Y → core X = a → (xt X = m + 1 ∨ xt X = m) → m + 1 ∈ Y →
      (m + 1 < m ∨ 1 ∈ Y ∨ ∃ w ∈ Y, m + 1 < w) → False := by
    intro X Y h h0 h1 h2 h3
    have h4 := xt_mem (h.1.1.nonempty (by omega : 1 ≤ k))
    rcases h1 with h1 | h1
    · exact Finset.disjoint_left.mp h.1.2.2 (h1 ▸ h4) h2
    · rcases h3 with h3 | h3 | ⟨w, hw, h3⟩
      · omega
      · have h5 : m + 1 + 1 ∈ X := top_mem (m := m + 1) (by omega) hm (almostInter_symm h) h3 h2
        rw [← insert_xt (h.1.1.nonempty (by omega : 1 ≤ k)), h0, h1] at h5
        rcases Finset.mem_insert.mp h5 with h6 | h6
        · omega
        · have := hal _ h6
          omega
      · have h5 := (h.1.2.1.1 w hw).2
        have h6 : w = m + 1 + 1 := by omega
        exact h.1.2.1.2.2.1 _ h2 (h6 ▸ hw)
  rcases lab₂_mem hk ℓ a b h.1.1 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ <;>
    rcases lab₂_mem hk ℓ a b h.1.2.1 with ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩ | ⟨h4, h5⟩
  · obtain ⟨z, hz⟩ := hb
    have hzX : z ∈ core X := by
      rw [h1]
      exact hz
    have hzY : z ∈ core Y := by
      rw [h4]
      exact hz
    exact Finset.disjoint_left.mp hd (core_subset X hzX) (core_subset Y hzY)
  · omega
  · rw [← he, h3] at h4 h5
    exact mixed₁ h h1 h2 h4 h5
  · omega
  · obtain ⟨z, hz⟩ := ha
    have hzX : z ∈ core X := by
      rw [h1]
      exact hz
    have hzY : z ∈ core Y := by
      rw [h4]
      exact hz
    exact Finset.disjoint_left.mp hd (core_subset X hzX) (core_subset Y hzY)
  · rw [← he, h3] at h4 h5
    exact mixed₂ h h1 h2 h4 h5
  · rw [he, h6] at h1 h2
    exact mixed₁ (almostInter_symm h) h4 h5 h1 h2
  · rw [he, h6] at h1 h2
    exact mixed₂ (almostInter_symm h) h4 h5 h1 h2
  · rw [← he] at h4
    exact Finset.disjoint_left.mp hd h1 h4

/-- The only edge between sets with the cores `a`, `b` and labels at most `ℓ` is `(a ∪ {n}, b ∪ {n - 1})`. -/
theorem lab₂_old {m k ℓ : ℕ} (hk : 2 ≤ k) (hℓm : ℓ < m) {a b X Y : Finset ℕ} (hℓ : ℓ ∈ b) (ha : ∀ z ∈ a, z ≤ ℓ)
    (h : AlmostInter (m + 2) k X Y) (hX : lab₂ m ℓ a b X ≤ ℓ) (hY : lab₂ m ℓ a b Y ≤ ℓ) (hXa : core X = a)
    (hYb : core Y = b) : X = insert (m + 2) a ∧ Y = insert (m + 1) b := by
  have hVX := h.1.1
  have hVY := h.1.2.1
  have hxX := xt_mem (hVX.nonempty (by omega))
  have hxY := xt_mem (hVY.nonempty (by omega))
  have hy : m + 1 ≤ xt Y := by
    rcases lab₂_cases m ℓ a b Y with ⟨-, -, h1⟩ | ⟨-, -, h1⟩ | ⟨-, h1, -, h2⟩ | ⟨h1, -, h2, -⟩
    · omega
    · omega
    · omega
    · rcases xt_cases Y with ⟨-, h3⟩ | ⟨-, h3⟩
      · exact absurd ⟨hYb, Or.inl h3⟩ h1
      · have h4 := h3 ℓ (hYb ▸ hℓ)
        have h5 : ¬ xt Y < m := fun h6 => h2 ⟨Or.inr hYb, h4, h6⟩
        have h6 : xt Y ≠ m := fun h7 => h1 ⟨hYb, Or.inr h7⟩
        omega
  have hℓY : ℓ ∈ Y := core_subset Y (hYb ▸ hℓ)
  have hx : xt X = m + 2 := by
    have h1 : ¬ (ℓ < xt X ∧ xt X < m) ∧ xt X ≠ m + 1 ∧ xt X ≠ m := by
      rcases lab₂_cases m ℓ a b X with ⟨-, -, h1⟩ | ⟨-, -, h1⟩ | ⟨-, h1, -, h2⟩ | ⟨-, h1, h2, -⟩
      · omega
      · omega
      · omega
      · exact ⟨fun h3 => h2 ⟨Or.inl hXa, h3⟩, fun h3 => h1 ⟨hXa, Or.inl h3⟩, fun h3 => h1 ⟨hXa, Or.inr h3⟩⟩
    have h2 := (hVX.1 _ hxX).2
    by_cases h3 : ℓ < xt X
    · have h4 : ¬ xt X < m := fun h5 => h1.1 ⟨h3, h5⟩
      omega
    · exfalso
      refine no_two_above (almostInter_symm h) hℓY hxY (by omega) (fun x hx => ?_)
      have h5 : x ≤ ℓ := by
        rw [← insert_xt (hVX.nonempty (by omega : 1 ≤ k)), hXa] at hx
        rcases Finset.mem_insert.mp hx with rfl | h6
        · omega
        · exact ha x h6
      have h6 : x ≠ ℓ := fun e => Finset.disjoint_left.mp h.1.2.2 (e ▸ hx) hℓY
      omega
  have hy' : xt Y = m + 1 := by
    have h2 := (hVY.1 _ hxY).2
    have h3 : xt Y ≠ m + 2 := fun e => Finset.disjoint_left.mp h.1.2.2 (hx ▸ hxX) (e ▸ hxY)
    omega
  constructor
  · rw [← hXa, ← hx]
    exact (insert_xt (hVX.nonempty (by omega))).symm
  · rw [← hYb, ← hy']
    exact (insert_xt (hVY.nonempty (by omega))).symm

/-! ### The induction -/

/-- **For `k ≥ 1` and every edge `AB` of `XG(n,k)` there is a proper colouring of `XG(n,k) - AB` with the `n - 2k + 1`
colours `0, …, n - 2k`.** -/
theorem exists_col (n : ℕ) : ∀ k, 1 ≤ k → ∀ A B, AlmostInter n k A B →
    ∃ f : Finset ℕ → ℕ, (∀ X, f X ≤ n - 2 * k) ∧ ColFor n k A B f := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro k hk A B h0
  -- the case `n ∈ A`, `n ≥ 2k + 1`
  have top : ∀ {A B : Finset ℕ}, 2 * k + 1 ≤ n → AlmostInter n k A B → n ∈ A → ∃ f, ColFor n k A B f := by
    intro A B hn h0 hnA
    obtain ⟨m', rfl⟩ : ∃ m', n = m' + 1 := ⟨n - 1, by omega⟩
    by_cases hmB : m' ∈ B
    · obtain ⟨m, rfl⟩ : ∃ m, m' = m + 1 := ⟨m' - 1, by omega⟩
      by_cases hk1 : k = 1
      · subst hk1
        exact ⟨_, col_one h0 hnA hmB⟩
      · have hk2 : 2 ≤ k := by omega
        have hA := h0.1.1
        have hB := h0.1.2.1
        have hAI := core_down m hk2 h0
        by_cases h1B : 1 ∈ B
        · obtain ⟨f, -, hf⟩ := ih m (by omega) (k - 1) (by omega) _ _ hAI
          exact ⟨_, col_core hk2 (by omega) h0 hnA hmB h1B hf⟩
        · have xA : xt A = m + 2 := xt_top hA hnA
          have xB : xt B = m + 1 := xt_second (by omega) h0.1 hnA hmB h1B
          have eA : insert (m + 2) (core A) = A := by
            have h1 := insert_xt (hA.nonempty (by omega))
            rwa [xA] at h1
          have eB : insert (m + 1) (core B) = B := by
            have h1 := insert_xt (hB.nonempty (by omega))
            rwa [xB] at h1
          obtain ⟨ℓ, hℓmem, hℓle⟩ : ∃ ℓ ∈ core A ∪ core B, ∀ z ∈ core A ∪ core B, z ≤ ℓ := by
            obtain ⟨ℓ, h1, h2⟩ := Finset.exists_max_image (core A ∪ core B) (fun z : ℕ => z)
              ((core_nonempty hA hk2).mono Finset.subset_union_left)
            exact ⟨ℓ, h1, h2⟩
          have ha : ∀ z ∈ core A, z ≤ ℓ := fun z hz => hℓle z (Finset.mem_union_left _ hz)
          have hb : ∀ z ∈ core B, z ≤ ℓ := fun z hz => hℓle z (Finset.mem_union_right _ hz)
          have hℓm : ℓ ≤ m := by
            rcases Finset.mem_union.mp hℓmem with h1 | h1
            · have h2 := core_range hA ℓ h1
              have h3 : ℓ ≠ m + 1 := fun e => hA.2.2.1 _ (e ▸ core_subset A h1) hnA
              omega
            · rcases xt_cases B with ⟨h2, -⟩ | ⟨-, h2⟩
              · exact absurd h2 h1B
              · have := h2 ℓ h1
                omega
          have hℓ1 : 1 ≤ ℓ := by
            rcases Finset.mem_union.mp hℓmem with h1 | h1
            · exact one_le_core hA ℓ h1
            · exact one_le_core hB ℓ h1
          have hdown : ∀ z ∈ down (core A) ∪ down (core B), z ≤ ℓ - 1 := by
            intro z hz
            rcases Finset.mem_union.mp hz with h1 | h1
            · have := ha _ ((mem_down (one_le_core hA)).mp h1)
              omega
            · have := hb _ ((mem_down (one_le_core hB)).mp h1)
              omega
          have hkℓ : 2 * (k - 1) ≤ ℓ - 1 := le_of_pair hAI.1 hdown
          obtain ⟨f, hr, hf⟩ := ih (ℓ - 1) (by omega) (k - 1) (by omega) _ _
            (almostInter_down (by omega) hdown m (by omega) hAI)
          rcases Finset.mem_union.mp hℓmem with hℓA | hℓB
          · refine ⟨_, col_label hk2 hℓm (by omega) h0.1 hr hf (lab₁ m ℓ (core A) (core B)) ?_ ?_ ?_ ?_⟩
            · intro X hX
              rcases lab₁_cases m ℓ (core A) (core B) X with ⟨-, -, h1⟩ | ⟨-, -, h1, h2⟩ | ⟨-, -, h1⟩
              · omega
              · omega
              · have := sup_core_le hX
                omega
            · exact fun X Y h _ he => lab₁_sep hk2 (core_nonempty hA hk2) h he
            · intro X Y h hX hY h1 h2
              obtain ⟨h3, h4⟩ := lab₁_old hk2 hℓm hℓA hb h hX hY h1 h2
              exact ⟨h3.trans eA, h4.trans eB⟩
            · intro X hX hle z hz
              rcases lab₁_cases m ℓ (core A) (core B) X with ⟨-, -, h1⟩ | ⟨-, h1, -, h2⟩ | ⟨-, -, h1⟩
              · omega
              · omega
              · have h2 : z ≤ (core X).sup id := Finset.le_sup (f := id) hz
                omega
          · have hℓm' : ℓ < m := by
              have h1 : ℓ ≠ m := fun e => hB.2.2.1 _ (e ▸ core_subset B hℓB) hmB
              omega
            refine ⟨_, col_label hk2 hℓm (by omega) h0.1 hr hf (lab₂ m ℓ (core A) (core B)) ?_ ?_ ?_ ?_⟩
            · intro X hX
              rcases lab₂_cases m ℓ (core A) (core B) X with ⟨-, -, h1⟩ | ⟨-, -, h1⟩ | ⟨-, -, h1, h2⟩ | ⟨-, -, -, h1⟩
              · omega
              · omega
              · omega
              · have := sup_core_le hX
                omega
            · exact fun X Y h _ he => lab₂_sep hk2 (by omega) hℓm' (core_nonempty hA hk2) (core_nonempty hB hk2) ha hb h he
            · intro X Y h hX hY h1 h2
              obtain ⟨h3, h4⟩ := lab₂_old hk2 hℓm' hℓB ha h hX hY h1 h2
              exact ⟨h3.trans eA, h4.trans eB⟩
            · intro X hX hle z hz
              rcases lab₂_cases m ℓ (core A) (core B) X with ⟨-, -, h1⟩ | ⟨-, -, h1⟩ | ⟨-, h1, -, h2⟩ | ⟨-, -, -, h1⟩
              · omega
              · omega
              · omega
              · have h2 : z ≤ (core X).sup id := Finset.le_sup (f := id) hz
                omega
    · have hmA : m' ∉ A := fun h1 => h0.1.1.2.2.1 _ h1 hnA
      obtain ⟨f, hr, hf⟩ := ih m' (by omega) k hk _ _ (clone_inv hk (by omega) h0 hnA hmB).1
      exact ⟨_, col_clone hk (by omega) h0 hnA hmB hr hf⟩
  have h2k := le_of_pair h0.1 (union_le h0.1)
  have hex : ∃ f, ColFor n k A B f := by
    rcases Nat.eq_or_lt_of_le h2k with he | hlt
    · subst he
      exact ⟨_, col_base hk h0⟩
    · by_cases hnA : n ∈ A
      · exact top hlt h0 hnA
      · by_cases hnB : n ∈ B
        · obtain ⟨f, hf⟩ := top hlt (almostInter_symm h0) hnB
          exact ⟨f, hf.symm⟩
        · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          have hm : 2 * k ≤ m := by omega
          obtain ⟨f, hr, hf⟩ := ih m (by omega) k hk A B (almostInter_pred (isV_pred_of hk hm h0 hnA hnB)
            (isV_pred_of hk hm (almostInter_symm h0) hnB hnA) h0)
          exact ⟨_, col_old hk hm hr hf⟩
  obtain ⟨f, hf⟩ := hex
  exact hf.total

end SGCrit.QGXG
