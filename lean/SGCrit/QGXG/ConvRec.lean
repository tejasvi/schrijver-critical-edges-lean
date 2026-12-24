import SGCrit.QGXG.Conv

/-!
# Section 9: every almost-interlacing pair is obtained by the recursion (Proposition 9.11 of version 6 of the note)

* `base_inv`: the pairs of `C_{2k+1}` are the pairs `(I_j, I_{j ± 1})`.
* `KSRecInv EK EB`: the inclusions opposite to those of `KSRec`, as far as they are needed (version 6 of the note
  states them in Lemma 9.8): the edges of `QK(n-1,k)` are edges of `QB^black(n,k)` (`old`), the clone `cl(C, n)` of
  a black vertex `C` is adjacent to all white neighbours of `C` (`clone`), and all edges of the filled-in ball occur, with
  the labels `g_n` and `g'` (`fill`). There is no field for `E_3`, which is not needed (under `KSRecEq`, `E_3 ⊆ E_4`).
* `xg_sub_qg`: under `KSRecInv`, every almost-interlacing pair lies in `EK(n,k)`.
-/

namespace SGCrit.QGXG

/-- The element at distance `i` after `w` in `C_{2k+1}`. -/
def after (k w i : ℕ) : ℕ := if w + i ≤ 2 * k + 1 then w + i else w + i - (2 * k + 1)

/-- In `C_{2k+1}`, if `w` is the element outside `X ∪ Y` and the element after `w` lies in `X`, then the elements at odd
distance after `w` lie in `X` and those at even distance in `Y`. -/
theorem base_alt {k : ℕ} {X Y : Finset ℕ} (hp : IsPair (2 * k + 1) k X Y) {w : ℕ} (hw1 : 1 ≤ w) (hw2 : w ≤ 2 * k + 1)
    (hall : ∀ z, 1 ≤ z → z ≤ 2 * k + 1 → z ≠ w → z ∈ X ∪ Y) (h1 : after k w 1 ∈ X) :
    ∀ i, 1 ≤ i → i ≤ 2 * k → (i % 2 = 1 → after k w i ∈ X) ∧ (i % 2 = 0 → after k w i ∈ Y) := by
  obtain ⟨⟨hXr, hXk, hXs, hXw⟩, ⟨hYr, hYk, hYs, hYw⟩, hdj⟩ := hp
  intro i
  induction i with
  | zero => intro h; omega
  | succ i ih =>
    intro _ hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact ⟨fun _ => h1, fun h => by omega⟩
    · obtain ⟨o, e⟩ := ih hi0 (by omega)
      -- the next element is the cyclic successor, and it is not `w`
      have hin : after k w (i + 1) ∈ X ∪ Y := by
        apply hall <;> unfold after <;> split_ifs <;> omega
      have hsucc : ∀ Z : Finset ℕ, (∀ x ∈ Z, x + 1 ∉ Z) → ¬ (2 * k + 1 ∈ Z ∧ 1 ∈ Z) → after k w i ∈ Z →
          after k w (i + 1) ∉ Z := by
        intro Z hs hwr hZ hZ'
        unfold after at hZ hZ'
        split_ifs at hZ hZ' with c1 c2
        · exact hs _ hZ (by rwa [show w + i + 1 = w + (i + 1) by omega])
        · refine hwr ⟨?_, ?_⟩
          · rwa [show w + i = 2 * k + 1 by omega] at hZ
          · rwa [show w + (i + 1) - (2 * k + 1) = 1 by omega] at hZ'
        · omega
        · exact hs _ hZ (by rwa [show w + i - (2 * k + 1) + 1 = w + (i + 1) - (2 * k + 1) by omega])
      constructor
      · intro hodd
        rcases Finset.mem_union.mp hin with h | h
        · exact h
        · exact absurd h (hsucc Y hYs hYw (e (by omega)))
      · intro heven
        rcases Finset.mem_union.mp hin with h | h
        · exact absurd h (hsucc X hXs hXw (o (by omega)))
        · exact h

theorem base_eq {k : ℕ} {X Y : Finset ℕ} (hp : IsPair (2 * k + 1) k X Y) {w : ℕ} (hw1 : 1 ≤ w)
    (hw2 : w ≤ 2 * k + 1) (hall : ∀ z, 1 ≤ z → z ≤ 2 * k + 1 → z ≠ w → z ∈ X ∪ Y) (h1 : after k w 1 ∈ X) :
    X = I k (after k w 1) ∧ Y = I k (after k w 1 + 1) := by
  have halt := base_alt hp hw1 hw2 hall h1
  have hj : 1 ≤ after k w 1 ∧ after k w 1 ≤ 2 * k + 1 := by
    unfold after
    split_ifs <;> omega
  have hc1 := (I_isV (k := k) hj.1 (by omega)).2.1
  have hc2 := (I_isV (k := k) (j := after k w 1 + 1) (by omega) (by omega)).2.1
  constructor
  · symm
    apply Finset.eq_of_subset_of_card_le _ (by rw [hc1, hp.1.2.1])
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_range] at hi
    have h2 := (halt (2 * i + 1) (by omega) (by omega)).1 (by omega)
    have h3 : Ival k (after k w 1) i = after k w (2 * i + 1) := by
      unfold Ival after
      split_ifs <;> omega
    rw [h3]
    exact h2
  · symm
    apply Finset.eq_of_subset_of_card_le _ (by rw [hc2, hp.2.1.2.1])
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_range] at hi
    have h2 := (halt (2 * i + 2) (by omega) (by omega)).2 (by omega)
    have h3 : Ival k (after k w 1 + 1) i = after k w (2 * i + 2) := by
      unfold Ival after
      split_ifs <;> omega
    rw [h3]
    exact h2

/-- The pairs of `C_{2k+1}` are the pairs `(I_j, I_{j+1})` and `(I_{j+1}, I_j)`. -/
theorem base_inv {k : ℕ} (hk : 1 ≤ k) {A B : Finset ℕ} (hp : IsPair (2 * k + 1) k A B) :
    ∃ j, 1 ≤ j ∧ j ≤ 2 * k + 1 ∧ ((A = I k j ∧ B = I k (j + 1)) ∨ (A = I k (j + 1) ∧ B = I k j)) := by
  have hcard := hp.card_union
  have hsub : A ∪ B ⊆ Finset.Icc 1 (2 * k + 1) := by
    intro z hz
    rw [Finset.mem_Icc]
    rcases Finset.mem_union.mp hz with h | h
    · exact hp.1.1 z h
    · exact hp.2.1.1 z h
  obtain ⟨w, hwI, hwS⟩ : ∃ w ∈ Finset.Icc 1 (2 * k + 1), w ∉ A ∪ B := by
    apply Finset.exists_mem_notMem_of_card_lt_card
    rw [hcard, Nat.card_Icc]
    omega
  have heq : A ∪ B = (Finset.Icc 1 (2 * k + 1)).erase w := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      exact Finset.mem_erase.mpr ⟨fun h => hwS (h ▸ hz), hsub hz⟩
    · rw [Finset.card_erase_of_mem hwI, Nat.card_Icc, hcard]
      omega
  have hall : ∀ z, 1 ≤ z → z ≤ 2 * k + 1 → z ≠ w → z ∈ A ∪ B := by
    intro z h1 h2 hzw
    rw [heq]
    exact Finset.mem_erase.mpr ⟨hzw, Finset.mem_Icc.mpr ⟨h1, h2⟩⟩
  rw [Finset.mem_Icc] at hwI
  have hj : 1 ≤ after k w 1 ∧ after k w 1 ≤ 2 * k + 1 ∧ after k w 1 ≠ w := by
    unfold after
    split_ifs <;> omega
  refine ⟨after k w 1, hj.1, hj.2.1, ?_⟩
  rcases Finset.mem_union.mp (hall _ hj.1 hj.2.1 hj.2.2) with h | h
  · exact Or.inl (base_eq hp hwI.1 hwI.2 hall h)
  · have h2 := base_eq hp.symm hwI.1 hwI.2 (fun z a b c => by rw [Finset.union_comm]; exact hall z a b c) h
    exact Or.inr ⟨h2.2, h2.1⟩

/-- The inclusions opposite to those of `KSRec`, as far as they are needed for `xg_sub_qg`: the other halves of parts (1) and
(3) of Lemma 9.8, and `E_1 ∪ E_2 ∪ E_4 ⊆ EB(n,k)` in part (2) (in version 6 of the note). As `KSRec`, these properties are a
named input when they are used for the graphs of [KS17]. They hold in the construction of [KS17, Section 4]:

* `base`: `QK(2k+1,k)` is the circuit through all `I_j`. `one_old`, `one_new`: for `k = 1` the ball is the cone over
  `QK(n-1,1)` with apex `{n}`.
* `old`: no step removes an edge of `QK(n-1,k)`: cloning only adds faces, (B3) contracts edges between new vertices, and (B5)
  contracts a new vertex into an old one, which keeps its label.
* `clone`: (B1)–(B2) clone every black vertex of `QK(n-1,k)` while all white vertices are still on the interior boundary, so
  the clone of `C` is adjacent to all white neighbours of `C`, and the contractions keep them. For `n = 2k+2` the clones of
  `I_3, …, I_{2k+1}` and the two joins give the same edges, as `cl(I_1,n) = cl(I_3,n)` and `cl(I_2,n) = cl(I_{2k+1},n)`.
* `fill`: (B6)–(B9) add the whole colour-reversed ball `QB^white(n-2,k-1)`, relabelled by `g_n` (black) and `g'` (white).
* `swap`: by (K1)–(K3), `QK(n,k)` is the union of the ball and its antipodal copy. -/
structure KSRecInv (EK EB : ℕ → ℕ → Set (Finset ℕ × Finset ℕ)) : Prop where
  /-- Lemma 9.8(1): `(I_j, I_{j+1})` and `(I_{j+1}, I_j)` lie in `EK(2k+1, k)`. -/
  base : ∀ k, 1 ≤ k → ∀ j, 1 ≤ j → j ≤ 2 * k + 1 →
    (I k j, I k (j + 1)) ∈ EK (2 * k + 1) k ∧ (I k (j + 1), I k j) ∈ EK (2 * k + 1) k
  /-- Lemma 9.8(1): `EK(n - 1, 1) ⊆ EB(n, 1)` for `n ≥ 4`. -/
  one_old : ∀ n, 4 ≤ n → ∀ p ∈ EK (n - 1) 1, p ∈ EB n 1
  /-- Lemma 9.8(1): `({n}, {b}) ∈ EB(n, 1)` for `n ≥ 4` and `b ∈ [n - 1]`. -/
  one_new : ∀ n, 4 ≤ n → ∀ b, 1 ≤ b → b ≤ n - 1 → (({n}, {b}) : Finset ℕ × Finset ℕ) ∈ EB n 1
  /-- Lemma 9.8(2): `E_1 = EK(n - 1, k) ⊆ EB(n, k)`. -/
  old : ∀ n k, 2 ≤ k → 2 * k + 2 ≤ n → ∀ p ∈ EK (n - 1) k, p ∈ EB n k
  /-- Lemma 9.8(2): `E_2 ⊆ EB(n, k)`. -/
  clone : ∀ n k, 2 ≤ k → 2 * k + 2 ≤ n → ∀ C B, (C, B) ∈ EK (n - 1) k → (cl C n, B) ∈ EB n k
  /-- Lemma 9.8(2): `E_4 ⊆ EB(n, k)`. -/
  fill : ∀ n k, 2 ≤ k → 2 * k + 2 ≤ n → ∀ P Q, (P, Q) ∈ EB (n - 2) (k - 1) → (g n Q, g' n (k - 1) P) ∈ EB n k
  /-- Lemma 9.8(3): a pair of `EB(n, k)` and its reverse lie in `EK(n, k)`. -/
  swap : ∀ n k, 1 ≤ k → 2 * k + 2 ≤ n → ∀ A B, (A, B) ∈ EB n k → (A, B) ∈ EK n k ∧ (B, A) ∈ EK n k

/-- **The converse part of Theorem 1.5.** Under `KSRecInv`, every almost-interlacing pair of `C_n` lies in `EK(n,k)`. For
`n ≥ 2k + 2`, those pairs `(A, B)` with `n ∈ A` and those of two vertices of `SG(n-1,k)` lie in `EB(n,k)`. -/
theorem xg_sub_qg {EK EB : ℕ → ℕ → Set (Finset ℕ × Finset ℕ)} (hrec : KSRecInv EK EB) :
    ∀ n k, 1 ≤ k → 2 * k + 1 ≤ n → (∀ A B, AlmostInter n k A B → (A, B) ∈ EK n k) ∧
      (2 * k + 2 ≤ n → ∀ A B, AlmostInter n k A B → (n ∈ A ∨ (IsV (n - 1) k A ∧ IsV (n - 1) k B)) →
        (A, B) ∈ EB n k) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro k hk hn
  have hEB : 2 * k + 2 ≤ n → ∀ A B, AlmostInter n k A B → (n ∈ A ∨ (IsV (n - 1) k A ∧ IsV (n - 1) k B)) →
      (A, B) ∈ EB n k := by
    intro hn2 A B h hor
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [show m + 1 - 1 = m by omega] at hor
    by_cases hk1 : k = 1
    · subst hk1
      rcases hor with hnA | ⟨hA, hB⟩
      · -- `A = {n}`
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h.1.1.2.1
        obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp h.1.2.1.2.1
        rw [Finset.mem_singleton] at hnA
        subst hnA
        have h1 := h.1.2.1.1 b (Finset.mem_singleton_self b)
        have h2 : m + 1 ≠ b := by
          have := h.1.2.2
          rwa [Finset.disjoint_singleton] at this
        exact hrec.one_new (m + 1) (by omega) b h1.1 (by omega)
      · have h1 := (ih m (by omega) 1 le_rfl (by omega)).1 A B (almostInter_pred hA hB h)
        exact hrec.one_old (m + 1) (by omega) _ (by rw [show m + 1 - 1 = m by omega]; exact h1)
    · have hk2 : 2 ≤ k := by omega
      rcases hor with hnA | ⟨hA, hB⟩
      · by_cases hmB : m ∈ B
        · -- the filled-in ball
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          obtain ⟨P, Q, hAI, hQ, hP, hcond⟩ := fill_inv hk2 (by omega) h hnA hmB
          have h1 := (ih m' (by omega) (k - 1) (by omega) (by omega)).2 (by omega) P Q hAI hcond
          have h2 := hrec.fill (m' + 1 + 1) k hk2 hn2 P Q (by rw [show m' + 1 + 1 - 2 = m' by omega]; exact h1)
          rwa [show m' + 1 + 1 = m' + 2 by omega, hQ, hP] at h2
        · -- a clone
          obtain ⟨hAI, hcl⟩ := clone_inv hk (by omega) h hnA hmB
          have h1 := (ih m (by omega) k hk (by omega)).1 _ _ hAI
          have h2 := hrec.clone (m + 1) k hk2 hn2 _ _ (by rw [show m + 1 - 1 = m by omega]; exact h1)
          rwa [hcl] at h2
      · have h1 := (ih m (by omega) k hk (by omega)).1 A B (almostInter_pred hA hB h)
        exact hrec.old (m + 1) k hk2 hn2 _ (by rw [show m + 1 - 1 = m by omega]; exact h1)
  refine ⟨?_, hEB⟩
  intro A B h
  by_cases hn1 : n = 2 * k + 1
  · subst hn1
    obtain ⟨j, hj1, hj2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := base_inv hk h.1
    · exact (hrec.base k hk j hj1 hj2).1
    · exact (hrec.base k hk j hj1 hj2).2
  · have hn2 : 2 * k + 2 ≤ n := by omega
    by_cases hnA : n ∈ A
    · exact (hrec.swap n k hk hn2 A B (hEB hn2 A B h (Or.inl hnA))).1
    · by_cases hnB : n ∈ B
      · exact (hrec.swap n k hk hn2 B A (hEB hn2 B A (almostInter_symm h) (Or.inl hnB))).2
      · -- both sets are vertices of `SG(n-1,k)`
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have key : ∀ X Y : Finset ℕ, AlmostInter (m + 1) k X Y → m + 1 ∉ X → m + 1 ∉ Y → IsV (m + 1 - 1) k X := by
          intro X Y hXY hX hY
          obtain ⟨r, c, s, -⟩ := hXY.1.1
          rw [show m + 1 - 1 = m by omega]
          refine ⟨fun x hx => ⟨(r x hx).1, ?_⟩, c, s, fun h1 => hY (top_mem hk (by omega) hXY h1.2 h1.1)⟩
          have h1 := (r x hx).2
          have h2 : x ≠ m + 1 := fun e => hX (e ▸ hx)
          omega
        exact (hrec.swap (m + 1) k hk hn2 A B (hEB hn2 A B h
          (Or.inr ⟨key A B h hnA hnB, key B A (almostInter_symm h) hnB hnA⟩))).1

end SGCrit.QGXG
