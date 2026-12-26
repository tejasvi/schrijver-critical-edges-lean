import SGCrit.Ordered.Tucker

/-!
# Fan's lemma for sign vectors

`fan`: give every nonzero sign vector `X` on `n` coordinates a sign `s X` and a number `κ X < N`, such that `-X` has the opposite
sign and the same number, and such that comparable vectors with the same number have the same sign. Then there are `n` pairwise
comparable vectors `Z 0, …, Z (n - 1)` whose numbers increase and whose signs are `+, -, +, …`. This is Ky Fan's combinatorial lemma
(Ann. of Math. 56 (1952) 431–437) for the barycentric subdivision of the boundary of the cross-polytope. `fan_int` states it with
integer labels, as in the second statement of Lemma 10.4 of version 7 of the note.

Proof: by `exists_counted` some maximal chain is counted by `sg`, for the sign `(-1)^(κ X) · s X`. The matrix product that defines `sg`
is not zero only if the numbers of the members are different and the signs `s X` alternate in the order of the numbers, beginning
with `+` (`Pr_sorted`).
-/

namespace SGCrit.Ordered

open SGCrit.QGXG.Low

/-! ### The entries that are counted, in the order of their colours -/

section Sorted

variable {α : Type*}

theorem Tp_ne (i j : Fin 2) (h : Tp i j ≠ 0) : i.val = 0 ∧ j.val = 1 := by
  match i, j, h with
  | 0, 0, h => exact absurd rfl h
  | 0, 1, _ => exact ⟨rfl, rfl⟩
  | 1, 0, h => exact absurd rfl h
  | 1, 1, h => exact absurd rfl h

theorem Tm_ne (i j : Fin 2) (h : Tm i j ≠ 0) : i.val = 1 ∧ j.val = 0 := by
  match i, j, h with
  | 0, 0, h => exact absurd rfl h
  | 0, 1, h => exact absurd rfl h
  | 1, 0, _ => exact ⟨rfl, rfl⟩
  | 1, 1, h => exact absurd rfl h

theorem one_ne (i j : Fin 2) (h : (1 : Mat) i j ≠ 0) : i = j := by
  by_contra hne
  exact h (Matrix.one_apply_ne hne)

/-- The factor of one black entry of colour `N`: the state before it has the parity of `N`, and the state changes. -/
theorem mj_black {N : ℕ} {x : α} {i j : Fin 2} (h : mj N [x] [] i j ≠ 0) :
    (N + i.val) % 2 = 0 ∧ j.val = (i.val + 1) % 2 := by
  unfold mj at h
  rcases Nat.mod_two_eq_zero_or_one N with hN | hN
  · rw [ite_eq_left hN] at h
    change Tp i j ≠ 0 at h
    obtain ⟨h1, h2⟩ := Tp_ne i j h
    omega
  · rw [ite_eq_right (by omega)] at h
    change Tm i j ≠ 0 at h
    obtain ⟨h1, h2⟩ := Tm_ne i j h
    omega

/-- The factor of one white entry of colour `N`: the state before it has the other parity than `N`, and the state changes. -/
theorem mj_white {N : ℕ} {y : α} {i j : Fin 2} (h : mj N [] [y] i j ≠ 0) :
    (N + i.val) % 2 = 1 ∧ j.val = (i.val + 1) % 2 := by
  unfold mj at h
  rcases Nat.mod_two_eq_zero_or_one N with hN | hN
  · rw [ite_eq_left hN] at h
    change Tm i j ≠ 0 at h
    obtain ⟨h1, h2⟩ := Tm_ne i j h
    omega
  · rw [ite_eq_right (by omega)] at h
    change Tp i j ≠ 0 at h
    obtain ⟨h1, h2⟩ := Tp_ne i j h
    omega

/-- If the first row of the product `Pr c N a b` is not zero, then the entries of `a` and `b` have different colours; in the order
`g 0, g 1, …` of the colours, the entry `g i` is black if its colour has the parity of `i`, and white otherwise. -/
theorem Pr_sorted [Nonempty α] (c : α → ℕ) (N : ℕ) (a b : List α) (ha : ∀ x ∈ a, c x < N) (hb : ∀ y ∈ b, c y < N) (j : Fin 2)
    (h : Pr c N a b 0 j ≠ 0) :
    ∃ g : ℕ → α, j.val = (a.length + b.length) % 2 ∧ (∀ i, i < a.length + b.length → c (g i) < N) ∧
      (∀ i i', i < i' → i' < a.length + b.length → c (g i) < c (g i')) ∧
      ∀ i, i < a.length + b.length → (g i ∈ a ∧ (c (g i) + i) % 2 = 0) ∨ (g i ∈ b ∧ (c (g i) + i) % 2 = 1) := by
  induction N generalizing a b j with
  | zero =>
    have ea : a = [] := List.eq_nil_iff_forall_not_mem.mpr (fun x hx => Nat.not_lt_zero _ (ha x hx))
    have eb : b = [] := List.eq_nil_iff_forall_not_mem.mpr (fun x hx => Nat.not_lt_zero _ (hb x hx))
    subst ea eb
    change (1 : Mat) 0 j ≠ 0 at h
    have h1 := one_ne 0 j h
    subst h1
    exact ⟨fun _ => Classical.arbitrary α, rfl, fun i hi => absurd hi (Nat.not_lt_zero i),
      fun _ i' _ hi => absurd hi (Nat.not_lt_zero i'), fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ N ih =>
    change (Pr c N (rest c N a) (rest c N b) * mj N (cls c N a) (cls c N b)) 0 j ≠ 0 at h
    rw [Matrix.mul_apply] at h
    obtain ⟨i0, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 : Pr c N (rest c N a) (rest c N b) 0 i0 ≠ 0 := left_ne_zero_of_mul hi
    have h2 : mj N (cls c N a) (cls c N b) i0 j ≠ 0 := right_ne_zero_of_mul hi
    have ra : ∀ x ∈ rest c N a, c x < N := fun x hx => by
      have h5 := (mem_rest c N).mp hx
      have h6 := ha x h5.1
      have h7 := h5.2
      omega
    have rb : ∀ x ∈ rest c N b, c x < N := fun x hx => by
      have h5 := (mem_rest c N).mp hx
      have h6 := hb x h5.1
      have h7 := h5.2
      omega
    obtain ⟨g, hg0, hg1, hg2, hg3⟩ := ih _ _ ra rb i0 h1
    have h3 : (cls c N a).length + (cls c N b).length ≤ 1 := mj_length N (fun e => h2 (by rw [e]; rfl))
    have h5 := length_split c N a
    have h6 := length_split c N b
    obtain ⟨m, hm⟩ : ∃ m, m = (rest c N a).length + (rest c N b).length := ⟨_, rfl⟩
    rw [← hm] at hg0 hg1 hg2 hg3
    have hg4 : ∀ i, i < m → (g i ∈ a ∧ (c (g i) + i) % 2 = 0) ∨ (g i ∈ b ∧ (c (g i) + i) % 2 = 1) := by
      intro i hi
      rcases hg3 i hi with h7 | h7
      · exact Or.inl ⟨((mem_rest c N).mp h7.1).1, h7.2⟩
      · exact Or.inr ⟨((mem_rest c N).mp h7.1).1, h7.2⟩
    -- one more entry `x`, of colour `N`
    have hadd : ∀ x, c x = N → a.length + b.length = m + 1 → j.val = (m + 1) % 2 →
        ((x ∈ a ∧ (N + m) % 2 = 0) ∨ (x ∈ b ∧ (N + m) % 2 = 1)) →
        ∃ g : ℕ → α, j.val = (a.length + b.length) % 2 ∧ (∀ i, i < a.length + b.length → c (g i) < N + 1) ∧
          (∀ i i', i < i' → i' < a.length + b.length → c (g i) < c (g i')) ∧
          ∀ i, i < a.length + b.length → (g i ∈ a ∧ (c (g i) + i) % 2 = 0) ∨ (g i ∈ b ∧ (c (g i) + i) % 2 = 1) := by
      intro x hx hl hj hs
      rw [hl]
      refine ⟨fun i => if i = m then x else g i, hj, ?_, ?_, ?_⟩
      · intro i hi
        show c (if i = m then x else g i) < N + 1
        by_cases h7 : i = m
        · rw [ite_eq_left h7, hx]
          exact Nat.lt_succ_self N
        · rw [ite_eq_right h7]
          exact (hg1 i (by omega)).trans (Nat.lt_succ_self N)
      · intro i i' hii hi'
        show c (if i = m then x else g i) < c (if i' = m then x else g i')
        rw [ite_eq_right (show ¬ i = m by omega)]
        by_cases h7 : i' = m
        · rw [ite_eq_left h7, hx]
          exact hg1 i (by omega)
        · rw [ite_eq_right h7]
          exact hg2 i i' hii (by omega)
      · intro i hi
        show ((if i = m then x else g i) ∈ a ∧ (c (if i = m then x else g i) + i) % 2 = 0) ∨
          ((if i = m then x else g i) ∈ b ∧ (c (if i = m then x else g i) + i) % 2 = 1)
        by_cases h7 : i = m
        · rw [ite_eq_left h7, hx, h7]
          exact hs
        · rw [ite_eq_right h7]
          exact hg4 i (by omega)
    rcases hP : cls c N a with _ | ⟨x, _ | ⟨x', P⟩⟩
    · rcases hQ : cls c N b with _ | ⟨y, _ | ⟨y', Q⟩⟩
      · -- no entry of colour `N`
        rw [hP, hQ] at h2
        rw [hP] at h5
        rw [hQ] at h6
        have h7 : i0 = j := by
          apply one_ne i0 j
          unfold mj at h2
          rw [ite_self] at h2
          exact h2
        have hl : a.length + b.length = m := by
          simp only [List.length_nil] at h5 h6
          omega
        rw [hl, ← h7]
        exact ⟨g, hg0, fun i hi => (hg1 i hi).trans (Nat.lt_succ_self N), hg2, hg4⟩
      · -- one white entry
        have hy := (mem_cls c N).mp (show y ∈ cls c N b by rw [hQ]; exact List.mem_singleton_self y)
        rw [hP, hQ] at h2
        rw [hP] at h5
        rw [hQ] at h6
        obtain ⟨h7, h8⟩ := mj_white h2
        simp only [List.length_nil, List.length_singleton] at h5 h6
        exact hadd y hy.2 (by omega) (by omega) (Or.inr ⟨hy.1, by omega⟩)
      · exfalso
        rw [hP, hQ] at h3
        simp only [List.length_nil, List.length_cons] at h3
        omega
    · rcases hQ : cls c N b with _ | ⟨y, Q⟩
      · -- one black entry
        have hx := (mem_cls c N).mp (show x ∈ cls c N a by rw [hP]; exact List.mem_singleton_self x)
        rw [hP, hQ] at h2
        rw [hP] at h5
        rw [hQ] at h6
        obtain ⟨h7, h8⟩ := mj_black h2
        simp only [List.length_nil, List.length_singleton] at h5 h6
        exact hadd x hx.2 (by omega) (by omega) (Or.inl ⟨hx.1, by omega⟩)
      · exfalso
        rw [hP, hQ] at h3
        simp only [List.length_nil, List.length_cons] at h3
        omega
    · exfalso
      rw [hP] at h3
      simp only [List.length_cons] at h3
      omega

end Sorted

/-! ### Fan's lemma -/

/-- **Fan's lemma** for sign vectors, with the label `± (κ X + 1)` for `X`, where the sign is `+` if `s X`: if `-X` has the opposite
label and no two comparable vectors have opposite labels, then there are `n` pairwise comparable vectors with increasing absolute
values and with the signs `+, -, +, …`. -/
theorem fan {n N : ℕ} (s : SV → Bool) (κ : SV → ℕ) (hκ : ∀ X, Vec n X → κ X < N) (hs : ∀ X, Vec n X → s X.swap = !s X)
    (hκs : ∀ X, Vec n X → κ X.swap = κ X)
    (hc : ∀ X Y, Vec n X → Vec n Y → X ≤ Y → κ X = κ Y → s X = s Y) :
    ∃ Z : ℕ → SV, (∀ i, i < n → Vec n (Z i)) ∧ (∀ i j, i < n → j < n → Z i ≤ Z j ∨ Z j ≤ Z i) ∧
      (∀ i j, i < j → j < n → κ (Z i) < κ (Z j)) ∧ ∀ i, i < n → s (Z i) = decide (i % 2 = 0) := by
  classical
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    exact ⟨fun _ => (∅, ∅), fun i hi => absurd hi (Nat.not_lt_zero i), fun i _ hi => absurd hi (Nat.not_lt_zero i),
      fun _ j _ hj => absurd hj (Nat.not_lt_zero j), fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) (hκ _ ((vec_un 0).mono h0))
  obtain ⟨κ', hκ'⟩ : ∃ κ' : SV → ℕ, ∀ X, κ' X = if Vec n X then κ X else 0 := ⟨_, fun _ => rfl⟩
  have e : ∀ X, Vec n X → κ' X = κ X := fun X hX => by rw [hκ', ite_eq_left hX]
  have eN : ∀ X, κ' X < N := by
    intro X
    rw [hκ']
    split_ifs with h
    · exact hκ X h
    · exact hN
  -- the sign for which `sg` counts
  obtain ⟨s', hs'⟩ : ∃ s' : SV → Bool, ∀ X, s' X = if κ' X % 2 = 0 then s X else !s X := ⟨_, fun _ => rfl⟩
  have a2 : ∀ X, Vec n X → s' X.swap = !s' X := by
    intro X hX
    rw [hs', hs', e _ hX.swap, e X hX, hκs X hX, hs X hX]
    split_ifs <;> rfl
  have a3 : ∀ X, Vec n X → κ' X.swap = κ' X := fun X hX => by
    rw [e _ hX.swap, e X hX]
    exact hκs X hX
  have a4 : ∀ X Y, Vec n X → Vec n Y → X ≤ Y → κ' X = κ' Y → s' X = s' Y := by
    intro X Y hX hY hXY h
    rw [hs', hs', h]
    rw [e X hX, e Y hY] at h
    rw [hc X Y hX hY hXY h]
  obtain ⟨l, hl, h⟩ := exists_counted s' κ' eN a2 a3 a4
  have hrow : ∃ j : Fin 2, Pr κ' N (l.filter s') (l.filter (fun X => !s' X)) 0 j ≠ 0 := by
    by_contra h5
    have h6 : ∀ j : Fin 2, Pr κ' N (l.filter s') (l.filter (fun X => !s' X)) 0 j = 0 := fun j => by
      by_contra h7
      exact h5 ⟨j, h7⟩
    apply h
    show Pr κ' N _ _ 0 0 + Pr κ' N _ _ 0 1 = 0
    rw [h6 0, h6 1, add_zero]
  obtain ⟨j0, hj0⟩ := hrow
  obtain ⟨Z, -, -, hZ2, hZ3⟩ := Pr_sorted κ' N _ _ (fun X _ => eN X) (fun X _ => eN X) j0 hj0
  rw [filter_length s' l, hl.1] at hZ2 hZ3
  have hm : ∀ i, i < n → Z i ∈ l := by
    intro i hi
    rcases hZ3 i hi with h6 | h6
    · exact (List.mem_filter.mp h6.1).1
    · exact (List.mem_filter.mp h6.1).1
  have hV : ∀ i, i < n → Vec n (Z i) := fun i hi => hl.2.2 _ (hm i hi)
  refine ⟨Z, hV, fun i j hi hj => comparable_of_pairwise hl.2.1 (hm i hi) (hm j hj), ?_, ?_⟩
  · intro i j hij hj
    have h6 := hZ2 i j hij hj
    rwa [e _ (hV i (hij.trans hj)), e _ (hV j hj)] at h6
  · intro i hi
    rcases hZ3 i hi with ⟨h7, h8⟩ | ⟨h7, h8⟩
    · have h9 : s' (Z i) = true := (List.mem_filter.mp h7).2
      rw [hs'] at h9
      by_cases h10 : κ' (Z i) % 2 = 0
      · rw [ite_eq_left h10] at h9
        rw [h9]
        exact (decide_eq_true (by omega)).symm
      · rw [ite_eq_right h10] at h9
        have h11 : s (Z i) = false := by simpa using h9
        rw [h11]
        exact (decide_eq_false (by omega)).symm
    · have h9 : (!s' (Z i)) = true := (List.mem_filter.mp h7).2
      have h12 : s' (Z i) = false := by simpa using h9
      rw [hs'] at h12
      by_cases h10 : κ' (Z i) % 2 = 0
      · rw [ite_eq_left h10] at h12
        rw [h12]
        exact (decide_eq_false (by omega)).symm
      · rw [ite_eq_right h10] at h12
        have h11 : s (Z i) = true := by simpa using h12
        rw [h11]
        exact (decide_eq_true (by omega)).symm

/-- **Fan's lemma** with integer labels (Lemma 10.4 of the note, second statement): let `lam` give every nonzero sign vector on `n`
coordinates one of the labels `±1, …, ±m`, such that `lam (-X) = -lam X` for all `X` and `lam X ≠ -lam Y` whenever `X ≤ Y`. Then there
are `n` pairwise comparable vectors `Z 0, …, Z (n - 1)` with the labels `j_1, -j_2, j_3, …, (-1)^(n - 1) j_n`, where
`1 ≤ j_1 < j_2 < ⋯ < j_n ≤ m`. (The vectors are different, so in the order `≤` they form a maximal chain.) -/
theorem fan_int {n m : ℕ} (lam : SV → ℤ) (h0 : ∀ X, Vec n X → lam X ≠ 0) (h1 : ∀ X, Vec n X → (lam X).natAbs ≤ m)
    (h2 : ∀ X, Vec n X → lam X.swap = -lam X) (h3 : ∀ X Y, Vec n X → Vec n Y → X ≤ Y → lam X ≠ -lam Y) :
    ∃ Z : ℕ → SV, (∀ i, i < n → Vec n (Z i)) ∧ (∀ i j, i < n → j < n → Z i ≤ Z j ∨ Z j ≤ Z i) ∧
      (∀ i j, i < j → j < n → (lam (Z i)).natAbs < (lam (Z j)).natAbs) ∧ ∀ i, i < n → (0 < lam (Z i) ↔ i % 2 = 0) := by
  obtain ⟨a, b, c, d⟩ := int_labels lam h0 h1 h2 h3
  obtain ⟨Z, hZ1, hZ2, hZ3, hZ4⟩ := fan (fun X => decide (0 < lam X)) (fun X => (lam X).natAbs - 1) a b c d
  refine ⟨Z, hZ1, hZ2, fun i j hij hj => ?_, fun i hi => decide_eq_decide.mp (hZ4 i hi)⟩
  have h5 : (lam (Z i)).natAbs - 1 < (lam (Z j)).natAbs - 1 := hZ3 i j hij hj
  omega

end SGCrit.Ordered
