import SGCrit.QGXG.Conv

/-!
# Section 9: the map `X ↦ core(X) - 1` and the levels below

Preparations for the colouring of `XG(n,k)` without an edge (`SGCrit.QGXG.Col`).

* `almostInter_down`: an almost-interlacing pair contained in `[1, M]` is almost-interlacing in `C_M`.
* `no_two_above`: in an almost-interlacing pair `(X, Y)`, the set `X` does not contain two elements that are larger than all
  elements of `Y`.
* `xt X`, the element of `X` outside `core(X)`: `1` if `1 ∈ X`, and `max X` otherwise.
* `core_down`: for `k ≥ 2`, if `(X, Y)` is almost-interlacing in `C_n`, then `(core(X) - 1, core(Y) - 1)` is
  almost-interlacing in `C_{n-2}`; so `X ↦ core(X) - 1` is a homomorphism from `XG(n,k)` to `XG(n-2,k-1)` (Corollary
  9.12 of version 6 of the note). The map is the map `f` of [KS17, Section 3], which sends disjoint sets to disjoint
  sets. The proof is an induction on `n` with the steps `almostInter_pred`, `clone_inv` and `fill_core` of
  `SGCrit.QGXG.Conv`.
-/

namespace SGCrit.QGXG

/-- If neither set of an almost-interlacing pair contains `n`, both are vertices of `SG(n-1,k)` (`n = m + 1`). -/
theorem isV_pred_of {m k : ℕ} (hk : 1 ≤ k) (hm : 2 * k ≤ m) {X Y : Finset ℕ} (h : AlmostInter (m + 1) k X Y)
    (hX : m + 1 ∉ X) (hY : m + 1 ∉ Y) : IsV m k X := by
  obtain ⟨r, c, s, -⟩ := h.1.1
  refine ⟨fun x hx => ⟨(r x hx).1, ?_⟩, c, s, fun h1 => hY (top_mem hk hm h h1.2 h1.1)⟩
  have h1 := (r x hx).2
  have h2 : x ≠ m + 1 := fun e => hX (e ▸ hx)
  omega

/-- A pair contained in `[1, M]` has `2k ≤ M`. -/
theorem le_of_pair {n k M : ℕ} {X Y : Finset ℕ} (h : IsPair n k X Y) (hM : ∀ z ∈ X ∪ Y, z ≤ M) : 2 * k ≤ M := by
  have h1 : X ∪ Y ⊆ Finset.Icc 1 M := by
    intro z hz
    refine Finset.mem_Icc.mpr ⟨?_, hM z hz⟩
    rcases Finset.mem_union.mp hz with h2 | h2
    · exact (h.1.1 z h2).1
    · exact (h.2.1.1 z h2).1
  have h2 := Finset.card_le_card h1
  rw [h.card_union, Nat.card_Icc] at h2
  omega

/-- A pair contained in `[1, M]` that avoids some element of `[1, M]` has `2k + 1 ≤ M`. -/
theorem lt_of_pair {n k M w : ℕ} {X Y : Finset ℕ} (h : IsPair n k X Y) (hM : ∀ z ∈ X ∪ Y, z ≤ M) (hw : 1 ≤ w)
    (hwM : w ≤ M) (hwS : w ∉ X ∪ Y) : 2 * k + 1 ≤ M := by
  have h1 : insert w (X ∪ Y) ⊆ Finset.Icc 1 M := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Finset.mem_Icc.mpr ⟨hw, hwM⟩
    · refine Finset.mem_Icc.mpr ⟨?_, hM z hz⟩
      rcases Finset.mem_union.mp hz with h2 | h2
      · exact (h.1.1 z h2).1
      · exact (h.2.1.1 z h2).1
  have h2 := Finset.card_le_card h1
  rw [Finset.card_insert_of_notMem hwS, h.card_union, Nat.card_Icc] at h2
  omega

theorem union_le {n k : ℕ} {X Y : Finset ℕ} (h : IsPair n k X Y) : ∀ z ∈ X ∪ Y, z ≤ n := by
  intro z hz
  rcases Finset.mem_union.mp hz with h2 | h2
  · exact (h.1.1 z h2).2
  · exact (h.2.1.1 z h2).2

/-- An almost-interlacing pair contained in `[1, M]` is almost-interlacing in `C_M`. -/
theorem almostInter_down {k M : ℕ} (hk : 1 ≤ k) {X Y : Finset ℕ} (hM : ∀ z ∈ X ∪ Y, z ≤ M) (m : ℕ) (hm : M ≤ m)
    (h : AlmostInter m k X Y) : AlmostInter M k X Y := by
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m hm ih =>
    have h2 : 2 * k ≤ m := (le_of_pair h.1 hM).trans hm
    have hX : m + 1 ∉ X := fun h1 => by
      have := hM _ (Finset.mem_union_left _ h1)
      omega
    have hY : m + 1 ∉ Y := fun h1 => by
      have := hM _ (Finset.mem_union_right _ h1)
      omega
    exact ih (almostInter_pred (isV_pred_of hk h2 h hX hY) (isV_pred_of hk h2 (almostInter_symm h) hY hX) h)

/-- In an almost-interlacing pair `(X, Y)` the set `X` does not contain two elements larger than all elements of `Y`. -/
theorem no_two_above {n k : ℕ} {X Y : Finset ℕ} (h : AlmostInter n k X Y) {z₁ z₂ : ℕ} (h1 : z₁ ∈ X) (h2 : z₂ ∈ X)
    (h12 : z₁ < z₂) (hY : ∀ y ∈ Y, y < z₁) : False := by
  obtain ⟨hp, P, hcs, halt⟩ := h
  have hF := (altOK_iff_F hp hcs).mp halt
  -- the next element after `z₁`
  have hne : ((X ∪ Y).filter (fun s => z₁ < s)).Nonempty :=
    ⟨z₂, Finset.mem_filter.mpr ⟨Finset.mem_union_left _ h2, h12⟩⟩
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image _ (fun s : ℕ => s) hne
  obtain ⟨hvS, hzv⟩ := Finset.mem_filter.mp hv
  have hvX : v ∈ X := (Finset.mem_union.mp hvS).resolve_right (fun h3 => by
    have := hY v h3
    omega)
  have hd : ∀ p ∈ P, p.2 < z₁ ∧ p.1 < z₁ := by
    intro p hpP
    obtain ⟨-, ⟨b, hb, hdb⟩, -⟩ := profile hp hcs hpP
    have h3 := hY b hb
    have h4 := hcs.c_mem p hpP
    have h5 := hcs.d_mem p hpP
    omega
  have e := hF z₁ (Finset.mem_union_left _ h1) v hvS
  have hrk : rk (X ∪ Y) v = rk (X ∪ Y) z₁ + 1 := by
    refine rk_gap_lt hvS hzv ?_
    rintro s hs ⟨h3, h4⟩
    have h5 : v ≤ s := hmin s (Finset.mem_filter.mpr ⟨hs, h3⟩)
    omega
  unfold F at e
  rw [cD_all (fun p hpP => (hd p hpP).1.le), cC_none (fun p hpP => (hd p hpP).2),
    cD_all (fun p hpP => ((hd p hpP).1.trans hzv).le), cC_none (fun p hpP => (hd p hpP).2.trans hzv), hrk] at e
  have i1 : ind X z₁ = 1 := by simp [ind, h1]
  have i2 : ind X v = 1 := by simp [ind, hvX]
  rw [i1, i2] at e
  omega

/-! ### The core and the element outside it -/

/-- The element of `X` outside `core(X)`: `1` if `1 ∈ X`, and `max X` otherwise. -/
def xt (X : Finset ℕ) : ℕ := if 1 ∈ X then 1 else X.sup id

theorem core_eq_erase (X : Finset ℕ) : core X = X.erase (xt X) := by
  unfold core xt
  split_ifs <;> rfl

theorem core_subset (X : Finset ℕ) : core X ⊆ X := by
  rw [core_eq_erase]
  exact Finset.erase_subset _ _

theorem xt_mem {X : Finset ℕ} (hX : X.Nonempty) : xt X ∈ X := by
  unfold xt
  split_ifs with h
  · exact h
  · obtain ⟨z, hz, he⟩ := Finset.exists_mem_eq_sup X hX id
    rw [he]
    exact hz

theorem insert_xt {X : Finset ℕ} (hX : X.Nonempty) : insert (xt X) (core X) = X := by
  rw [core_eq_erase, Finset.insert_erase (xt_mem hX)]

theorem one_notMem_core (X : Finset ℕ) : 1 ∉ core X := by
  unfold core
  split_ifs with h
  · exact fun h1 => (Finset.mem_erase.mp h1).1 rfl
  · exact fun h1 => h (Finset.mem_of_mem_erase h1)

/-- The element outside the core is `1`, or it is larger than all elements of the core. -/
theorem xt_cases (X : Finset ℕ) : (1 ∈ X ∧ xt X = 1) ∨ (1 ∉ X ∧ ∀ z ∈ core X, z < xt X) := by
  by_cases h : 1 ∈ X
  · exact Or.inl ⟨h, ite_eq_left h⟩
  · refine Or.inr ⟨h, fun z hz => ?_⟩
    have e : xt X = X.sup id := ite_eq_right h
    rw [core_eq_erase, e] at hz
    rw [e]
    have h1 : z ≤ X.sup id := Finset.le_sup (f := id) (Finset.mem_of_mem_erase hz)
    exact lt_of_le_of_ne h1 (Finset.mem_erase.mp hz).1

theorem core_range {n k : ℕ} {X : Finset ℕ} (hX : IsV n k X) : ∀ z ∈ core X, 2 ≤ z ∧ z + 1 ≤ n := by
  intro z hz
  have h1 := hX.1 z (core_subset X hz)
  have h2 : z ≠ 1 := fun e => one_notMem_core X (e ▸ hz)
  have h3 : z ≠ n := by
    rintro rfl
    rcases xt_cases X with ⟨h4, -⟩ | ⟨-, h4⟩
    · exact hX.2.2.2 ⟨core_subset X hz, h4⟩
    · have h5 := h4 z hz
      have h6 := (hX.1 _ (xt_mem ⟨z, core_subset X hz⟩)).2
      omega
  omega

theorem IsV.nonempty {n k : ℕ} {X : Finset ℕ} (hX : IsV n k X) (hk : 1 ≤ k) : X.Nonempty := by
  rw [← Finset.card_pos, hX.2.1]
  omega

theorem card_core {n k : ℕ} {X : Finset ℕ} (hX : IsV n k X) (hk : 1 ≤ k) : (core X).card = k - 1 := by
  rw [core_eq_erase, Finset.card_erase_of_mem (xt_mem (hX.nonempty hk)), hX.2.1]

theorem core_nonempty {n k : ℕ} {X : Finset ℕ} (hX : IsV n k X) (hk : 2 ≤ k) : (core X).Nonempty := by
  rw [← Finset.card_pos, card_core hX (by omega)]
  omega

theorem mem_down {Y : Finset ℕ} (hY : ∀ y ∈ Y, 1 ≤ y) {z : ℕ} : z ∈ down Y ↔ z + 1 ∈ Y := by
  have h := succ_mem_shift (Y := down Y) (y := z)
  rw [shift_down hY] at h
  exact h.symm

theorem down_inj {X Y : Finset ℕ} (hX : ∀ x ∈ X, 1 ≤ x) (hY : ∀ y ∈ Y, 1 ≤ y) (h : down X = down Y) : X = Y := by
  have h1 := congrArg shift h
  rwa [shift_down hX, shift_down hY] at h1

theorem one_le_core {n k : ℕ} {X : Finset ℕ} (hX : IsV n k X) : ∀ z ∈ core X, 1 ≤ z := fun z hz => by
  have := core_range hX z hz
  omega

/-- If `X` is a vertex of `SG(n,k)`, `k ≥ 2`, then `core(X) - 1` is a vertex of `SG(n-2,k-1)` (`n = m + 2`). -/
theorem isV_down_core {m k : ℕ} (hk : 2 ≤ k) {X : Finset ℕ} (hX : IsV (m + 2) k X) : IsV m (k - 1) (down (core X)) := by
  have h1 := one_le_core hX
  refine ⟨fun z hz => ?_, ?_, fun z hz hz1 => ?_, ?_⟩
  · have := core_range hX _ ((mem_down h1).mp hz)
    omega
  · rw [← card_shift, shift_down h1, card_core hX (by omega)]
  · exact hX.2.2.1 _ (core_subset X ((mem_down h1).mp hz)) (core_subset X ((mem_down h1).mp hz1))
  · rintro ⟨h2, h3⟩
    have h4 := core_subset X ((mem_down h1).mp h2)
    have h5 := core_subset X ((mem_down h1).mp h3)
    rcases xt_cases X with ⟨h6, -⟩ | ⟨-, h6⟩
    · exact hX.2.2.1 1 h6 h5
    · have h7 := h6 _ ((mem_down h1).mp h2)
      have h8 := xt_mem (hX.nonempty (by omega))
      have h9 := (hX.1 _ h8).2
      have h10 : xt X = m + 1 + 1 := by omega
      exact hX.2.2.1 _ h4 (h10 ▸ h8)

theorem disjoint_down_core {n k : ℕ} {X Y : Finset ℕ} (h : IsPair n k X Y) : Disjoint (down (core X)) (down (core Y)) := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  exact Finset.disjoint_left.mp h.2.2 (core_subset X ((mem_down (one_le_core h.1)).mp hz))
    (core_subset Y ((mem_down (one_le_core h.2.1)).mp hz'))

/-- If `n ∈ X`, then `core(X) = X ∖ {n}`. -/
theorem xt_top {n k : ℕ} {X : Finset ℕ} (hX : IsV n k X) (hn : n ∈ X) : xt X = n := by
  rcases xt_cases X with ⟨h1, -⟩ | ⟨-, h1⟩
  · exact absurd ⟨hn, h1⟩ hX.2.2.2
  · by_contra hne
    have h2 : n ∈ core X := by
      rw [core_eq_erase]
      exact Finset.mem_erase.mpr ⟨fun e => hne e.symm, hn⟩
    have := core_range hX n h2
    omega

/-- The step `n ∈ X`, `n - 1 ∈ Y` of `core_down` (`n = m + 2`). -/
theorem fill_down {m k : ℕ} (hk : 2 ≤ k) {X Y : Finset ℕ} (h : AlmostInter (m + 2) k X Y) (hnX : m + 2 ∈ X)
    (hmY : m + 1 ∈ Y) : AlmostInter m (k - 1) (down (core X)) (down (core Y)) := by
  have hX := h.1.1
  have hY := h.1.2.1
  have eX : insert (m + 2) (shift (down (core X))) = X := by
    rw [shift_down (one_le_core hX)]
    have h1 := insert_xt (hX.nonempty (by omega))
    rwa [xt_top hX hnX] at h1
  have eY : insert (xt Y) (shift (down (core Y))) = Y := by
    rw [shift_down (one_le_core hY)]
    exact insert_xt (hY.nonempty (by omega))
  have hy : xt Y = 1 ∨ xt Y = m + 1 := by
    rcases xt_cases Y with ⟨-, h1⟩ | ⟨-, h1⟩
    · exact Or.inl h1
    · right
      have h2 := xt_mem (hY.nonempty (by omega))
      have h3 := (hY.1 _ h2).2
      have h4 : xt Y ≠ m + 2 := fun e => Finset.disjoint_left.mp h.1.2.2 hnX (e ▸ h2)
      by_contra hne
      have h5 : m + 1 ∈ core Y := by
        rw [core_eq_erase]
        exact Finset.mem_erase.mpr ⟨fun e => hne e.symm, hmY⟩
      have := h1 _ h5
      omega
  refine almostInter_symm (fill_core hk hy ⟨isV_down_core hk hY, isV_down_core hk hX, (disjoint_down_core h.1).symm⟩
    ?_ ?_ ?_)
  · rw [shift_down (one_le_core hY), core_eq_erase]
    exact fun h1 => (Finset.mem_erase.mp h1).1 rfl
  · rw [eX, eY]
    exact h
  · rw [eY]
    exact hmY

/-- Moving `n` to `n - 1` does not change the core (`n = m + 1`). -/
theorem core_move {m k : ℕ} {X Y : Finset ℕ} (hk : 1 ≤ k) (hm : 2 * k ≤ m) (h : AlmostInter (m + 1) k X Y)
    (hnX : m + 1 ∈ X) (hmY : m ∉ Y) : core (insert m (X.erase (m + 1))) = core X := by
  obtain ⟨h1, h2⟩ := clone_inv hk hm h hnX hmY
  have h3 : m + 1 ∉ core (insert m (X.erase (m + 1))) := fun h4 => by
    have := core_range h1.1.1 _ h4
    omega
  have h5 : core X = X.erase (m + 1) := by rw [core_eq_erase, xt_top h.1.1 hnX]
  rw [h5, ← Finset.erase_insert h3]
  exact congrArg (fun Z => Finset.erase Z (m + 1)) h2

/-- **The map `X ↦ core(X) - 1` is a homomorphism from `XG(n,k)` to `XG(n-2,k-1)`** (`n = m + 2`, `k ≥ 2`). -/
theorem core_down (m : ℕ) : ∀ {k : ℕ}, 2 ≤ k → ∀ {X Y : Finset ℕ}, AlmostInter (m + 2) k X Y →
    AlmostInter m (k - 1) (down (core X)) (down (core Y)) := by
  induction m with
  | zero =>
    intro k hk X Y h
    have := le_of_pair h.1 (union_le h.1)
    omega
  | succ m ih =>
    intro k hk X Y h
    -- the case `n ∈ X`
    have top : ∀ {X Y : Finset ℕ}, AlmostInter (m + 1 + 2) k X Y → m + 1 + 2 ∈ X →
        AlmostInter (m + 1) (k - 1) (down (core X)) (down (core Y)) := by
      intro X Y h hnX
      by_cases hmY : m + 1 + 1 ∈ Y
      · exact fill_down hk h hnX hmY
      · have hmX : m + 1 + 1 ∉ X := fun h1 => h.1.1.2.2.1 _ h1 hnX
        have h1 : 2 * k + 1 ≤ m + 1 + 2 := lt_of_pair h.1 (union_le h.1) (by omega : 1 ≤ m + 1 + 1) (by omega)
          (fun h2 => (Finset.mem_union.mp h2).elim hmX hmY)
        have h2 : AlmostInter (m + 2 + 1) k X Y := h
        have h3 := (clone_inv (by omega) (by omega) h2 hnX hmY).1
        have h4 := ih hk h3
        rw [core_move (by omega) (by omega) h2 hnX hmY] at h4
        exact almostInter_succ h4
    by_cases hnX : m + 1 + 2 ∈ X
    · exact top h hnX
    · by_cases hnY : m + 1 + 2 ∈ Y
      · exact almostInter_symm (top (almostInter_symm h) hnY)
      · have h1 : 2 * k ≤ m + 2 := le_of_pair h.1 (fun z hz => by
          have h2 := union_le h.1 z hz
          have h3 : z ≠ m + 1 + 2 := by
            rintro rfl
            exact (Finset.mem_union.mp hz).elim hnX hnY
          omega)
        have h2 : AlmostInter (m + 2 + 1) k X Y := h
        exact almostInter_succ (ih hk (almostInter_pred (isV_pred_of (by omega) h1 h2 hnX hnY)
          (isV_pred_of (by omega) h1 (almostInter_symm h2) hnY hnX) h2))

end SGCrit.QGXG
