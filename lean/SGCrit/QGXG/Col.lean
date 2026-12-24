import SGCrit.QGXG.CoreDown

/-!
# Section 9: a colouring of `XG(n,k)` without an edge

For every edge `AB` of `XG(n,k)`, the graph `XG(n,k) - AB` has a proper colouring with `n - 2k + 1` colours, for all
`k ≥ 1` and `n ≥ 2k` (Proposition 9.13 of version 6 of the note; cf. [KS2, Theorem 1.1]). The proof is an induction on
`n`; this file has the steps, and the induction is `exists_col` in `SGCrit.QGXG.ColInd`. `ColFor n k A B f` says that
`f` is such a colouring, with the colours `0, …, n - 2k`.

* `n = 2k`: `AB` is the only edge (`col_base`).
* `n ∉ A ∪ B` (`col_old`): the sets that contain `n` get a new colour, the others the colour of `XG(n-1,k) - AB`.
* `n ∈ A`, `n - 1 ∉ B` (`col_clone`): the sets that contain `n - 1` get a new colour, the others the colour of
  `XG(n-1,k) - CB`, `C = (A ∖ {n}) ∪ {n - 1}`, after moving `n` to `n - 1`.
* `n ∈ A`, `n - 1 ∈ B`, `k = 1` (`col_one`): `{n - 1}` and `{n}` get the same colour.
* `n ∈ A`, `n - 1 ∈ B`, `k ≥ 2`, `1 ∈ B` (`col_core`): `X` gets the colour of `core(X) - 1` in `XG(n-2,k-1)` without the edge
  `(core(A) - 1)(core(B) - 1)`.
* `n ∈ A`, `n - 1 ∈ B`, `k ≥ 2`, `1 ∉ B`: let `ℓ` be the largest element of `core(A) ∪ core(B)`. A set `X` with
  `max core(X) ≤ ℓ` gets the colour of `core(X) - 1` in `XG(ℓ-1,k-1)` without the edge `(core(A) - 1)(core(B) - 1)`, and
  the other sets get a new colour `[max core(X)]`. The sets with the core of `A` or of `B` are treated separately, by
  their element outside the core: the label `t` is `lab₁` if `ℓ ∈ A` and `lab₂` if `ℓ ∈ B`; sets with `t ≤ ℓ` keep the
  old colour, and those with `t > ℓ` get the new colour `[t]` (`col_label`).
-/

namespace SGCrit.QGXG

/-- `f` is a proper colouring of `XG(n,k) - AB` with the colours `0, …, n - 2k`. -/
def ColFor (n k : ℕ) (A B : Finset ℕ) (f : Finset ℕ → ℕ) : Prop :=
  (∀ X, IsV n k X → f X ≤ n - 2 * k) ∧
    ∀ X Y, AlmostInter n k X Y → f X = f Y → (X = A ∧ Y = B) ∨ (X = B ∧ Y = A)

theorem ColFor.symm {n k : ℕ} {A B : Finset ℕ} {f : Finset ℕ → ℕ} (h : ColFor n k A B f) : ColFor n k B A f :=
  ⟨h.1, fun X Y hXY he => (h.2 X Y hXY he).symm⟩

/-- The colours of the sets that are not vertices may be taken in the same range. -/
theorem ColFor.total {n k : ℕ} {A B : Finset ℕ} {f : Finset ℕ → ℕ} (h : ColFor n k A B f) :
    ∃ g : Finset ℕ → ℕ, (∀ X, g X ≤ n - 2 * k) ∧ ColFor n k A B g := by
  classical
  have h1 : ∀ X, (if IsV n k X then f X else 0) ≤ n - 2 * k := by
    intro X
    split_ifs with hX
    · exact h.1 X hX
    · exact Nat.zero_le _
  refine ⟨fun X => if IsV n k X then f X else 0, h1, fun X _ => h1 X, fun X Y hXY he => ?_⟩
  have he' : (if IsV n k X then f X else 0) = (if IsV n k Y then f Y else 0) := he
  rw [ite_eq_left hXY.1.1, ite_eq_left hXY.1.2.1] at he'
  exact h.2 X Y hXY he'

/-! ### `n = 2k` -/

/-- Two pairs of `C_{2k}` with `1` in both first sets are equal. -/
theorem pair_unique {k : ℕ} {X Y A B : Finset ℕ} (h : IsPair (2 * k) k X Y) (h0 : IsPair (2 * k) k A B) (h1 : 1 ∈ X)
    (h2 : 1 ∈ A) : X = A ∧ Y = B := by
  -- the two sets of a pair cover `[1, 2k]`
  have cover : ∀ {X Y : Finset ℕ}, IsPair (2 * k) k X Y → ∀ z, 1 ≤ z → z ≤ 2 * k → z ∈ X ∪ Y := by
    intro X Y h z hz1 hz2
    have h3 : X ∪ Y ⊆ Finset.Icc 1 (2 * k) := by
      intro w hw
      refine Finset.mem_Icc.mpr ⟨?_, union_le h w hw⟩
      rcases Finset.mem_union.mp hw with h4 | h4
      · exact (h.1.1 w h4).1
      · exact (h.2.1.1 w h4).1
    have h4 : X ∪ Y = Finset.Icc 1 (2 * k) := by
      apply Finset.eq_of_subset_of_card_le h3
      rw [h.card_union, Nat.card_Icc]
      omega
    rw [h4]
    exact Finset.mem_Icc.mpr ⟨hz1, hz2⟩
  -- consecutive elements lie in different sets
  have next : ∀ {X Y : Finset ℕ}, IsPair (2 * k) k X Y → ∀ z, 1 ≤ z → z + 1 ≤ 2 * k → (z + 1 ∈ X ↔ z ∉ X) := by
    intro X Y h z hz1 hz2
    constructor
    · exact fun h3 h4 => h.1.2.2.1 z h4 h3
    · intro h3
      have h4 : z ∈ Y := (Finset.mem_union.mp (cover h z hz1 (by omega))).resolve_left h3
      exact (Finset.mem_union.mp (cover h (z + 1) (by omega) hz2)).resolve_right (h.2.1.2.2.1 z h4)
  have key : ∀ z, 1 ≤ z → z ≤ 2 * k → (z ∈ X ↔ z ∈ A) := by
    intro z hz1
    induction z, hz1 using Nat.le_induction with
    | base => exact fun _ => iff_of_true h1 h2
    | succ z hz1 ih =>
      intro hz2
      rw [next h z hz1 hz2, next h0 z hz1 hz2, ih (by omega)]
  have hXA : X = A := by
    ext z
    constructor
    · exact fun h3 => (key z (h.1.1 z h3).1 (h.1.1 z h3).2).mp h3
    · exact fun h3 => (key z (h0.1.1 z h3).1 (h0.1.1 z h3).2).mpr h3
  refine ⟨hXA, ?_⟩
  ext z
  constructor
  · intro h3
    have h4 : z ∉ A := by
      rw [← hXA]
      exact fun h5 => Finset.disjoint_left.mp h.2.2 h5 h3
    exact (Finset.mem_union.mp (cover h0 z (h.2.1.1 z h3).1 (h.2.1.1 z h3).2)).resolve_left h4
  · intro h3
    have h4 : z ∉ X := by
      rw [hXA]
      exact fun h5 => Finset.disjoint_left.mp h0.2.2 h5 h3
    exact (Finset.mem_union.mp (cover h z (h0.2.1.1 z h3).1 (h0.2.1.1 z h3).2)).resolve_left h4

/-- `C_{2k}` has only one pair of disjoint vertices, up to the order. -/
theorem col_base {k : ℕ} (hk : 1 ≤ k) {A B : Finset ℕ} (h0 : AlmostInter (2 * k) k A B) :
    ColFor (2 * k) k A B (fun _ => 0) := by
  refine ⟨fun _ _ => Nat.zero_le _, fun X Y h _ => ?_⟩
  have one : ∀ {X Y : Finset ℕ}, IsPair (2 * k) k X Y → 1 ∈ X ∨ 1 ∈ Y := by
    intro X Y h
    by_contra hno
    have h1 := lt_of_pair h (union_le h) (le_refl 1) (by omega) (fun h2 => hno (Finset.mem_union.mp h2))
    omega
  rcases one h.1 with h1 | h1 <;> rcases one h0.1 with h2 | h2
  · exact Or.inl (pair_unique h.1 h0.1 h1 h2)
  · exact Or.inr (pair_unique h.1 h0.1.symm h1 h2)
  · exact Or.inr ((pair_unique h.1.symm h0.1 h1 h2).symm)
  · exact Or.inl ((pair_unique h.1.symm h0.1.symm h1 h2).symm)

/-! ### `n ∉ A ∪ B` -/

theorem col_old {m k : ℕ} (hk : 1 ≤ k) (hm : 2 * k ≤ m) {A B : Finset ℕ} {f : Finset ℕ → ℕ}
    (hr : ∀ X, f X ≤ m - 2 * k) (hf : ColFor m k A B f) :
    ColFor (m + 1) k A B (fun X => if m + 1 ∈ X then m + 1 - 2 * k else f X) := by
  refine ⟨fun X _ => ?_, fun X Y h he => ?_⟩
  · show (if m + 1 ∈ X then m + 1 - 2 * k else f X) ≤ m + 1 - 2 * k
    have := hr X
    split_ifs <;> omega
  · have he' : (if m + 1 ∈ X then m + 1 - 2 * k else f X) = (if m + 1 ∈ Y then m + 1 - 2 * k else f Y) := he
    have h1 := hr X
    have h2 := hr Y
    by_cases hX : m + 1 ∈ X
    · rw [ite_eq_left hX, ite_eq_right (Finset.disjoint_left.mp h.1.2.2 hX)] at he'
      omega
    · by_cases hY : m + 1 ∈ Y
      · rw [ite_eq_right hX, ite_eq_left hY] at he'
        omega
      · rw [ite_eq_right hX, ite_eq_right hY] at he'
        exact hf.2 X Y (almostInter_pred (isV_pred_of hk hm h hX hY)
          (isV_pred_of hk hm (almostInter_symm h) hY hX) h) he'

/-! ### `n ∈ A`, `n - 1 ∉ B` -/

/-- Move `n` to `n - 1` (`n = m + 1`). -/
def mv (m : ℕ) (X : Finset ℕ) : Finset ℕ := if m + 1 ∈ X then insert m (X.erase (m + 1)) else X

theorem col_clone {m k : ℕ} (hk : 1 ≤ k) (hm : 2 * k ≤ m) {A B : Finset ℕ} (h0 : AlmostInter (m + 1) k A B)
    (hnA : m + 1 ∈ A) (hmB : m ∉ B) {f : Finset ℕ → ℕ} (hr : ∀ X, f X ≤ m - 2 * k)
    (hf : ColFor m k (insert m (A.erase (m + 1))) B f) :
    ColFor (m + 1) k A B (fun X => if m ∈ X then m + 1 - 2 * k else f (mv m X)) := by
  -- the case `n ∈ X`
  have half : ∀ X Y, AlmostInter (m + 1) k X Y → m ∉ Y → m + 1 ∈ X → f (insert m (X.erase (m + 1))) = f Y →
      X = A ∧ Y = B := by
    intro X Y h hmY hnX he
    obtain ⟨h1, h2⟩ := clone_inv hk hm h hnX hmY
    rcases hf.2 _ _ h1 he with ⟨h3, h4⟩ | ⟨-, h4⟩
    · exact ⟨h2.symm.trans ((congrArg (fun Z => cl Z (m + 1)) h3).trans (clone_inv hk hm h0 hnA hmB).2), h4⟩
    · exact absurd (by rw [h4]; exact Finset.mem_insert_self m _) hmY
  refine ⟨fun X _ => ?_, fun X Y h he => ?_⟩
  · show (if m ∈ X then m + 1 - 2 * k else f (mv m X)) ≤ m + 1 - 2 * k
    have := hr (mv m X)
    split_ifs <;> omega
  · have he' : (if m ∈ X then m + 1 - 2 * k else f (mv m X)) = (if m ∈ Y then m + 1 - 2 * k else f (mv m Y)) := he
    have h1 := hr (mv m X)
    have h2 := hr (mv m Y)
    by_cases hX : m ∈ X
    · rw [ite_eq_left hX, ite_eq_right (Finset.disjoint_left.mp h.1.2.2 hX)] at he'
      omega
    · by_cases hY : m ∈ Y
      · rw [ite_eq_right hX, ite_eq_left hY] at he'
        omega
      · rw [ite_eq_right hX, ite_eq_right hY] at he'
        by_cases hnX : m + 1 ∈ X
        · have hnY : m + 1 ∉ Y := Finset.disjoint_left.mp h.1.2.2 hnX
          unfold mv at he'
          rw [ite_eq_left hnX, ite_eq_right hnY] at he'
          exact Or.inl (half X Y h hY hnX he')
        · by_cases hnY : m + 1 ∈ Y
          · unfold mv at he'
            rw [ite_eq_right hnX, ite_eq_left hnY] at he'
            exact Or.inr ((half Y X (almostInter_symm h) hX hnY he'.symm).symm)
          · unfold mv at he'
            rw [ite_eq_right hnX, ite_eq_right hnY] at he'
            rcases hf.2 X Y (almostInter_pred (isV_pred_of hk hm h hnX hnY)
              (isV_pred_of hk hm (almostInter_symm h) hnY hnX) h) he' with ⟨h3, -⟩ | ⟨-, h3⟩
            · exact absurd (by rw [h3]; exact Finset.mem_insert_self m _) hX
            · exact absurd (by rw [h3]; exact Finset.mem_insert_self m _) hY

/-! ### `n ∈ A`, `n - 1 ∈ B` -/

/-- The case `k = 1`: `XG(n,1)` is the complete graph. -/
theorem col_one {m : ℕ} {A B : Finset ℕ} (h0 : AlmostInter (m + 2) 1 A B) (hnA : m + 2 ∈ A) (hmB : m + 1 ∈ B) :
    ColFor (m + 2) 1 A B (fun X => min (X.sup id) (m + 1) - 1) := by
  refine ⟨fun X _ => ?_, fun X Y h he => ?_⟩
  · show min (X.sup id) (m + 1) - 1 ≤ m + 2 - 2 * 1
    omega
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h.1.1.2.1
    obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp h.1.2.1.2.1
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h0.1.1.2.1
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp h0.1.2.1.2.1
    have ha : m + 2 = a := Finset.mem_singleton.mp hnA
    have hb : m + 1 = b := Finset.mem_singleton.mp hmB
    have hx := h.1.1.1 x (Finset.mem_singleton_self x)
    have hy := h.1.2.1.1 y (Finset.mem_singleton_self y)
    have hxy : x ≠ y := by
      have := h.1.2.2
      rwa [Finset.disjoint_singleton] at this
    have he' : min (({x} : Finset ℕ).sup id) (m + 1) - 1 = min (({y} : Finset ℕ).sup id) (m + 1) - 1 := he
    rw [Finset.sup_singleton, Finset.sup_singleton] at he'
    simp only [id] at he'
    have h1 : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by omega
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

/-- The case `1 ∈ B`, `k ≥ 2`. -/
theorem col_core {m k : ℕ} (hk : 2 ≤ k) (hm : 2 * k ≤ m + 1) {A B : Finset ℕ} (h0 : AlmostInter (m + 2) k A B)
    (hnA : m + 2 ∈ A) (hmB : m + 1 ∈ B) (h1B : 1 ∈ B) {f : Finset ℕ → ℕ}
    (hf : ColFor m (k - 1) (down (core A)) (down (core B)) f) :
    ColFor (m + 2) k A B (fun X => f (down (core X))) := by
  have hA := h0.1.1
  have hB := h0.1.2.1
  have xA : insert (m + 2) (core A) = A := by
    have h1 := insert_xt (hA.nonempty (by omega))
    rwa [xt_top hA hnA] at h1
  have eB : xt B = 1 := ite_eq_left h1B
  have xB : insert 1 (core B) = B := by
    have h1 := insert_xt (hB.nonempty (by omega))
    rwa [eB] at h1
  have hmc : m + 1 ∈ core B := by
    rw [core_eq_erase, eB]
    exact Finset.mem_erase.mpr ⟨by omega, hmB⟩
  have half : ∀ X Y, AlmostInter (m + 2) k X Y → down (core X) = down (core A) → down (core Y) = down (core B) →
      X = A ∧ Y = B := by
    intro X Y h h1 h2
    have hX := h.1.1
    have hY := h.1.2.1
    have h3 : core X = core A := down_inj (one_le_core hX) (one_le_core hA) h1
    have h4 : core Y = core B := down_inj (one_le_core hY) (one_le_core hB) h2
    have hmY : m + 1 ∈ core Y := h4 ▸ hmc
    have h1Y : 1 ∈ Y := by
      rcases xt_cases Y with ⟨h5, -⟩ | ⟨-, h5⟩
      · exact h5
      · exfalso
        have h6 := h5 _ hmY
        have h7 := xt_mem (hY.nonempty (by omega))
        have h8 := (hY.1 _ h7).2
        have h9 : xt Y = m + 1 + 1 := by omega
        exact hY.2.2.1 _ (core_subset Y hmY) (h9 ▸ h7)
    have hnX : m + 1 + 1 ∈ X := top_mem (m := m + 1) (by omega) hm (almostInter_symm h) h1Y (core_subset Y hmY)
    constructor
    · have h5 := insert_xt (hX.nonempty (by omega))
      rw [xt_top hX hnX, h3] at h5
      exact h5.symm.trans xA
    · have h5 := insert_xt (hY.nonempty (by omega))
      rw [show xt Y = 1 from ite_eq_left h1Y, h4] at h5
      exact h5.symm.trans xB
  refine ⟨fun X hX => ?_, fun X Y h he => ?_⟩
  · have h1 := hf.1 _ (isV_down_core hk hX)
    show f (down (core X)) ≤ m + 2 - 2 * k
    omega
  · rcases hf.2 _ _ (core_down m hk h) he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (half X Y h h1 h2)
    · exact Or.inr ((half Y X (almostInter_symm h) h2 h1).symm)

/-- The case `1 ∉ B`, `k ≥ 2`, from a labelling `t` of the vertices: a vertex with `t X ≤ ℓ` gets the colour of
`core(X) - 1` in `XG(ℓ-1,k-1)`, the others get the new colours `[t X]`. -/
theorem col_label {m k ℓ : ℕ} (hk : 2 ≤ k) (hℓm : ℓ ≤ m) (hkℓ : 2 * k ≤ ℓ + 1) {A B : Finset ℕ} {f : Finset ℕ → ℕ}
    (h0 : IsPair (m + 2) k A B)
    (hr : ∀ X, f X ≤ ℓ - 1 - 2 * (k - 1)) (hf : ColFor (ℓ - 1) (k - 1) (down (core A)) (down (core B)) f)
    (t : Finset ℕ → ℕ) (t1 : ∀ X, IsV (m + 2) k X → t X ≤ m + 1)
    (t2 : ∀ X Y, AlmostInter (m + 2) k X Y → ℓ < t X → t X = t Y → False)
    (t3 : ∀ X Y, AlmostInter (m + 2) k X Y → t X ≤ ℓ → t Y ≤ ℓ → core X = core A → core Y = core B → X = A ∧ Y = B)
    (t4 : ∀ X, IsV (m + 2) k X → t X ≤ ℓ → ∀ z ∈ core X, z ≤ ℓ) :
    ColFor (m + 2) k A B (fun X => if ℓ < t X then t X + 1 - 2 * k else f (down (core X))) := by
  refine ⟨fun X hX => ?_, fun X Y h he => ?_⟩
  · show (if ℓ < t X then t X + 1 - 2 * k else f (down (core X))) ≤ m + 2 - 2 * k
    have h1 := t1 X hX
    have h2 := hr (down (core X))
    split_ifs <;> omega
  · have he' : (if ℓ < t X then t X + 1 - 2 * k else f (down (core X))) =
        (if ℓ < t Y then t Y + 1 - 2 * k else f (down (core Y))) := he
    have h1 := hr (down (core X))
    have h2 := hr (down (core Y))
    have hX := h.1.1
    have hY := h.1.2.1
    by_cases hx : ℓ < t X
    · by_cases hy : ℓ < t Y
      · rw [ite_eq_left hx, ite_eq_left hy] at he'
        exact (t2 X Y h hx (by omega)).elim
      · rw [ite_eq_left hx, ite_eq_right hy] at he'
        omega
    · by_cases hy : ℓ < t Y
      · rw [ite_eq_right hx, ite_eq_left hy] at he'
        omega
      · rw [ite_eq_right hx, ite_eq_right hy] at he'
        have h3 := t4 X hX (not_lt.mp hx)
        have h4 := t4 Y hY (not_lt.mp hy)
        have h5 : AlmostInter (ℓ - 1) (k - 1) (down (core X)) (down (core Y)) := by
          refine almostInter_down (by omega) (fun z hz => ?_) m (by omega) (core_down m hk h)
          rcases Finset.mem_union.mp hz with h6 | h6
          · have := h3 _ ((mem_down (one_le_core hX)).mp h6)
            omega
          · have := h4 _ ((mem_down (one_le_core hY)).mp h6)
            omega
        rcases hf.2 _ _ h5 he' with ⟨h6, h7⟩ | ⟨h6, h7⟩
        · exact Or.inl (t3 X Y h (not_lt.mp hx) (not_lt.mp hy) (down_inj (one_le_core hX) (one_le_core h0.1) h6)
            (down_inj (one_le_core hY) (one_le_core h0.2.1) h7))
        · exact Or.inr ((t3 Y X (almostInter_symm h) (not_lt.mp hy) (not_lt.mp hx)
            (down_inj (one_le_core hY) (one_le_core h0.1) h7) (down_inj (one_le_core hX) (one_le_core h0.2.1) h6)).symm)

end SGCrit.QGXG
