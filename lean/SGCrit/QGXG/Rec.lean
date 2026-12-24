import SGCrit.QGXG.Base

/-!
# Section 9: the recursion of Kaiser and Stehlík, Lemma 9.9 and the induction of Theorem 1.5

* `I k j`: the sets `I_j` of `C_{2k+1}`; `I_pair`: `(I_j, I_{j+1})` is a pair of `SG(2k+1,k)`.
* `g' n k P`: `g_{n-1}(P)` if `P ∈ V(n - 3, k) = V_0(n - 2, k)`, and `g_n(P)` otherwise.
* `KSRec EK EB`: the named input, Lemma 9.8 of the note (the recursion of [KS17] for the labels of the edges of
  `QK(n,k)` and of the ball `QB^black(n,k)`), in the form used by the proof (the inclusions, with the
  non-singularity condition of `E_3` dropped, which the note remarks is not needed).
* `disj`: Lemma 9.9.
* `qg_sub_xg`: every pair in `EK(n,k)` (and, for `n ≥ 2k + 2`, in `EB(n,k)`) is almost-interlacing.
-/

namespace SGCrit.QGXG

/-- The `i`-th element `j + 2i` of `I_j`, reduced to `[2k + 1]`. -/
def Ival (k j i : ℕ) : ℕ := if j + 2 * i ≤ 2 * k + 1 then j + 2 * i else j + 2 * i - (2 * k + 1)

/-- `I_j = {j, j + 2, …, j + 2k - 2}` in `C_{2k+1}` (for `1 ≤ j ≤ 2k + 2`; `I_{2k+2} = I_1`). -/
def I (k j : ℕ) : Finset ℕ := (Finset.range k).image (Ival k j)

theorem I_isV {k j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 2 * k + 2) : IsV (2 * k + 1) k (I k j) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_range] at hi
    unfold Ival
    split_ifs <;> omega
  · rw [I, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi i' hi' h
    simp only [Finset.coe_range, Set.mem_Iio] at hi hi'
    unfold Ival at h
    split_ifs at h <;> omega
  · intro z hz hz1
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨i', hi', h⟩ := Finset.mem_image.mp hz1
    rw [Finset.mem_range] at hi hi'
    unfold Ival at h
    split_ifs at h <;> omega
  · rintro ⟨hN, h1⟩
    obtain ⟨i, hi, h⟩ := Finset.mem_image.mp hN
    obtain ⟨i', hi', h'⟩ := Finset.mem_image.mp h1
    rw [Finset.mem_range] at hi hi'
    unfold Ival at h h'
    split_ifs at h h' <;> omega

theorem I_pair {k j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 2 * k + 1) :
    IsPair (2 * k + 1) k (I k j) (I k (j + 1)) := by
  refine ⟨I_isV hj1 (by omega), I_isV (by omega) (by omega), ?_⟩
  rw [Finset.disjoint_left]
  intro z hz hz'
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨i', hi', h⟩ := Finset.mem_image.mp hz'
  rw [Finset.mem_range] at hi hi'
  unfold Ival at h
  split_ifs at h <;> omega

open Classical in
/-- `g'(P)` of Lemma 9.8: `g_{n-1}(P)` if `P ∈ V(n - 3, k)` (that is, `P ∈ V_0(n - 2, k)`, by `V_0(m,k) = V(m - 1,k)`
[KS17, Lemma 3]), and `g_n(P)` otherwise. -/
noncomputable def g' (n k : ℕ) (P : Finset ℕ) : Finset ℕ := if IsV (n - 3) k P then g (n - 1) P else g n P

/-- **The named input: Lemma 9.8 of the note** (the recursion of [KS17] for the labels of `QG(n,k)`), as properties of
two families of ordered pairs: `EK n k` (the pairs `(A, B)` such that the black copy of `A` and the white copy of `B`
are adjacent in `QK(n,k)`, so that `AB` is an edge of `QG(n,k)` exactly when `(A, B) ∈ EK n k`) and `EB n k` (the same
for the ball `QB^black(n,k)`). It is not proved here. It also encodes `V_0(m,k) = V(m - 1,k)` [KS17, Lemma 3] and the fact
that the labels are vertices (by the construction). -/
structure KSRec (EK EB : ℕ → ℕ → Set (Finset ℕ × Finset ℕ)) : Prop where
  /-- Lemma 9.8(1): `EK(2k+1, k)` consists of the pairs `(I_j, I_{j ± 1})`. -/
  base : ∀ k, 1 ≤ k → ∀ p ∈ EK (2 * k + 1) k,
    ∃ j, 1 ≤ j ∧ j ≤ 2 * k + 1 ∧ (p = (I k j, I k (j + 1)) ∨ p = (I k (j + 1), I k j))
  /-- Lemma 9.8(1): `EB(n, 1) ⊆ EK(n - 1, 1) ∪ {({n}, {b}) : b ∈ [n - 1]}` for `n ≥ 4`. -/
  one : ∀ n, 4 ≤ n → ∀ p ∈ EB n 1, p ∈ EK (n - 1) 1 ∨ ∃ b, 1 ≤ b ∧ b ≤ n - 1 ∧ p = ({n}, {b})
  /-- Lemma 9.8(2): for `k ≥ 2` and `n ≥ 2k + 2`, `EB(n,k) ⊆ E_1 ∪ E_2 ∪ E_3 ∪ E_4` (with `V_0(n - 1, k) = V(n - 2, k)`
  and without the non-singularity condition in `E_3`). -/
  step : ∀ n k, 2 ≤ k → 2 * k + 2 ≤ n → ∀ p ∈ EB n k,
    p ∈ EK (n - 1) k ∨
    (∃ C B, (C, B) ∈ EK (n - 1) k ∧ p = (cl C n, B)) ∨
    (∃ C Z, (C, Z) ∈ EK (n - 1) k ∧ IsV (n - 2) k Z ∧ p = (cl C n, cl Z (n - 1))) ∨
    (∃ P Q, (P, Q) ∈ EB (n - 2) (k - 1) ∧ p = (g n Q, g' n (k - 1) P))
  /-- Lemma 9.8(3): `EK(n,k) ⊆ EB(n,k) ∪ {(B, A) : (A, B) ∈ EB(n,k)}` for `n ≥ 2k + 2`. -/
  swap : ∀ n k, 1 ≤ k → 2 * k + 2 ≤ n → ∀ p ∈ EK n k, p ∈ EB n k ∨ (p.2, p.1) ∈ EB n k

theorem g_eq_insert (m : ℕ) (Y : Finset ℕ) : ∃ e, (e = 1 ∨ e = m) ∧ g m Y = insert e (shift Y) := by
  unfold g
  split_ifs
  · exact ⟨1, Or.inl rfl, rfl⟩
  · exact ⟨m, Or.inr rfl, rfl⟩

theorem g'_eq_insert (n k : ℕ) (P : Finset ℕ) :
    ∃ e, (e = 1 ∨ e = n - 1 ∨ e = n) ∧ g' n k P = insert e (shift P) := by
  unfold g'
  split_ifs
  · obtain ⟨e, he, h⟩ := g_eq_insert (n - 1) P
    exact ⟨e, by omega, h⟩
  · obtain ⟨e, he, h⟩ := g_eq_insert n P
    exact ⟨e, by omega, h⟩

theorem not_isV_of_mem {m k : ℕ} {P : Finset ℕ} (h : m ∈ P) : ¬ IsV (m - 1) k P := by
  intro hP
  have := (hP.1 m h).2
  have := (hP.1 m h).1
  omega

/-- **Lemma 9.9.** Let `k ≥ 2` and `n ≥ 2k + 2`, and assume that the pairs in `EB(n - 2, k - 1)` and in `EK(n - 3, k - 1)`
are pairs (of disjoint vertices). Then for every `(P, Q) ∈ EB(n - 2, k - 1)` the sets `g_n(Q)` and `g'(P)` are disjoint
elements of `V(n,k)`. (The note assumes only that the pairs in `EB(n - 2, k - 1)` are disjoint; its proof uses that labels
are vertices, which holds by the construction. Here this is a hypothesis, and only its vertex part is used for
`EK(n - 3, k - 1)`.) -/
theorem disj {EK EB : ℕ → ℕ → Set (Finset ℕ × Finset ℕ)} (hrec : KSRec EK EB) {n k : ℕ} (hk : 2 ≤ k)
    (hn : 2 * k + 2 ≤ n) (hB : ∀ p ∈ EB (n - 2) (k - 1), IsPair (n - 2) (k - 1) p.1 p.2)
    (hK : ∀ p ∈ EK (n - 3) (k - 1), IsPair (n - 3) (k - 1) p.1 p.2) {P Q : Finset ℕ}
    (hPQ : (P, Q) ∈ EB (n - 2) (k - 1)) :
    IsV n k (g n Q) ∧ IsV n k (g' n (k - 1) P) ∧ Disjoint (g n Q) (g' n (k - 1) P) := by
  have hp := hB _ hPQ
  have hk1 : k - 1 + 1 = k := by omega
  have hm1 : n - 2 - 1 = n - 3 := by omega
  -- the vertex properties ([KS17, Lemma 5])
  have hG1 : IsV n k (g n Q) := by
    have := g_isV (m := n) (by omega) hp.2.1
    rw [hk1] at this
    exact this
  have hG2 : IsV n k (g' n (k - 1) P) := by
    unfold g'
    split_ifs with hV
    · have := g_isV (m := n - 1) (by omega) (by rw [show n - 1 - 2 = n - 3 by omega]; exact hV)
      rw [hk1] at this
      have h' := this.succ
      rw [show n - 1 + 1 = n by omega] at h'
      exact h'
    · have := g_isV (m := n) (by omega) hp.1
      rw [hk1] at this
      exact this
  refine ⟨hG1, hG2, ?_⟩
  -- the two exceptional cases are impossible
  have hPr : ∀ z ∈ P, 1 ≤ z ∧ z ≤ n - 2 := hp.1.1
  have hQr : ∀ z ∈ Q, 1 ≤ z ∧ z ≤ n - 2 := hp.2.1.1
  have hdj : Disjoint P Q := hp.2.2
  -- (ii): `P ∈ V(n - 3, k - 1)` and `n - 2 ∈ Q` cannot both hold
  have hii : IsV (n - 3) (k - 1) P → n - 2 ∉ Q := by
    intro hV hmQ
    by_cases hk2 : k = 2
    · subst hk2
      rcases hrec.one (n - 2) (by omega) _ hPQ with h | ⟨b, -, -, h⟩
      · have := (hK _ (by rw [show n - 2 - 1 = n - 3 by omega] at h; exact h)).2.1.1 _ hmQ
        omega
      · have hPeq : P = {n - 2} := (Prod.mk.inj h).1
        have := (hV.1 (n - 2) (by rw [hPeq]; exact Finset.mem_singleton_self _)).2
        omega
    · rcases hrec.step (n - 2) (k - 1) (by omega) (by omega) _ hPQ with h | ⟨C, B, -, h⟩ | ⟨C, Z, -, -, h⟩ |
          ⟨P', Q', -, h⟩
      · have := (hK _ (by rw [hm1] at h; exact h)).2.1.1 _ hmQ
        omega
      · have hPeq : P = cl C (n - 2) := (Prod.mk.inj h).1
        exact not_isV_of_mem (m := n - 2) (P := P) (by rw [hPeq]; exact Finset.mem_insert_self _ _)
          (by rw [hm1]; exact hV)
      · have hPeq : P = cl C (n - 2) := (Prod.mk.inj h).1
        exact not_isV_of_mem (m := n - 2) (P := P) (by rw [hPeq]; exact Finset.mem_insert_self _ _)
          (by rw [hm1]; exact hV)
      · have hPeq : P = g (n - 2) Q' := (Prod.mk.inj h).1
        unfold g at hPeq
        split_ifs at hPeq with hq
        · -- `1 ∈ P` and `n - 3 ∈ P`, impossible in `V(n - 3, k - 1)`
          have h1 : 1 ∈ P := by rw [hPeq]; exact Finset.mem_insert_self _ _
          have h2 : n - 3 ∈ P := by
            rw [hPeq]
            apply Finset.mem_insert_of_mem
            rw [show n - 3 = n - 2 - 2 + 1 by omega]
            exact succ_mem_shift.mpr hq
          exact hV.2.2.2 ⟨h2, h1⟩
        · exact not_isV_of_mem (m := n - 2) (P := P) (by rw [hPeq]; exact Finset.mem_insert_self _ _)
            (by rw [hm1]; exact hV)
  -- (i): `n - 2 ∉ P ∪ Q` and `P ∉ V(n - 3, k - 1)` cannot all hold
  have hi : n - 2 ∉ P → n - 2 ∉ Q → IsV (n - 3) (k - 1) P := by
    intro hmP hmQ
    by_contra hV
    by_cases hk2 : k = 2
    · subst hk2
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hp.1.2.1
      apply hV
      have ha := hPr a (Finset.mem_singleton_self a)
      have han : a ≠ n - 2 := fun h => hmP (h ▸ Finset.mem_singleton_self a)
      refine ⟨fun z hz => ?_, Finset.card_singleton a, ?_, ?_⟩
      · rw [Finset.mem_singleton] at hz
        omega
      · intro z hz hz1
        rw [Finset.mem_singleton] at hz hz1
        omega
      · rintro ⟨h1, h2⟩
        rw [Finset.mem_singleton] at h1 h2
        omega
    · rcases hrec.step (n - 2) (k - 1) (by omega) (by omega) _ hPQ with h | ⟨C, B, -, h⟩ | ⟨C, Z, -, -, h⟩ |
          ⟨P', Q', -, h⟩
      · exact hV (hK _ (by rw [hm1] at h; exact h)).1
      · exact hmP (by rw [(Prod.mk.inj h).1]; exact Finset.mem_insert_self _ _)
      · exact hmP (by rw [(Prod.mk.inj h).1]; exact Finset.mem_insert_self _ _)
      · have hPeq : P = g (n - 2) Q' := (Prod.mk.inj h).1
        have hQeq : Q = g' (n - 2) (k - 1 - 1) P' := (Prod.mk.inj h).2
        unfold g at hPeq
        split_ifs at hPeq with hq
        · have h1 : 1 ∈ P := by rw [hPeq]; exact Finset.mem_insert_self _ _
          have h2 : n - 3 ∈ P := by
            rw [hPeq]
            apply Finset.mem_insert_of_mem
            rw [show n - 3 = n - 2 - 2 + 1 by omega]
            exact succ_mem_shift.mpr hq
          obtain ⟨e, he, hQe⟩ := g'_eq_insert (n - 2) (k - 1 - 1) P'
          have heQ : e ∈ Q := by rw [hQeq, hQe]; exact Finset.mem_insert_self _ _
          rcases he with rfl | rfl | rfl
          · exact Finset.disjoint_left.mp hdj h1 heQ
          · exact Finset.disjoint_left.mp hdj (by rw [show n - 2 - 1 = n - 3 by omega]; exact h2) heQ
          · exact hmQ heQ
        · exact hmP (by rw [hPeq]; exact Finset.mem_insert_self _ _)
  -- the disjointness
  have hPs : ∀ z ∈ shift P, 2 ≤ z ∧ z ≤ n - 1 := fun z hz =>
    ⟨shift_ge_two (fun y hy => (hPr y hy).1) hz, by have := shift_le (fun y hy => (hPr y hy).2) hz; omega⟩
  have hQs : ∀ z ∈ shift Q, 2 ≤ z ∧ z ≤ n - 1 := fun z hz =>
    ⟨shift_ge_two (fun y hy => (hQr y hy).1) hz, by have := shift_le (fun y hy => (hQr y hy).2) hz; omega⟩
  have hshdj : Disjoint (shift Q) (shift P) := by
    rw [Finset.disjoint_left]
    intro z hzQ hzP
    obtain ⟨a, ha, rfl⟩ := mem_shift.mp hzQ
    exact Finset.disjoint_left.mp hdj (succ_mem_shift.mp hzP) ha
  have key : ∀ x y, x ≠ y → x ∉ shift P → y ∉ shift Q →
      Disjoint (insert x (shift Q)) (insert y (shift P)) := by
    intro x y hxy hxP hyQ
    rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
    refine ⟨?_, hyQ, hshdj⟩
    rw [Finset.mem_insert]
    rintro (h | h)
    · exact hxy h
    · exact hxP h
  have h1P : 1 ∉ shift P := fun h => by have := (hPs 1 h).1; omega
  have h1Q : 1 ∉ shift Q := fun h => by have := (hQs 1 h).1; omega
  have hnP : n ∉ shift P := fun h => by have := (hPs n h).2; omega
  have hnQ : n ∉ shift Q := fun h => by have := (hQs n h).2; omega
  rw [g_eq n Q]
  by_cases hQm : n - 2 ∈ Q
  · rw [ite_eq_left hQm]
    have hV' : ¬ IsV (n - 3) (k - 1) P := fun hV => hii hV hQm
    have hg'e : g' n (k - 1) P = g n P := by
      unfold g'
      rw [ite_eq_right hV']
    have hPm : n - 2 ∉ P := fun h => Finset.disjoint_left.mp hdj h hQm
    rw [hg'e, g_eq n P, ite_eq_right hPm]
    exact key 1 n (by omega) h1P hnQ
  · rw [ite_eq_right hQm]
    by_cases hV : IsV (n - 3) (k - 1) P
    · have hg'e : g' n (k - 1) P = g (n - 1) P := by
        unfold g'
        rw [ite_eq_left hV]
      rw [hg'e, g_eq (n - 1) P]
      by_cases hP1 : n - 1 - 2 ∈ P
      · rw [ite_eq_left hP1]
        exact key n 1 (by omega) hnP h1Q
      · rw [ite_eq_right hP1]
        refine key n (n - 1) (by omega) hnP ?_
        rw [show n - 1 = n - 2 + 1 by omega, succ_mem_shift]
        exact hQm
    · have hg'e : g' n (k - 1) P = g n P := by
        unfold g'
        rw [ite_eq_right hV]
      rw [hg'e, g_eq n P]
      by_cases hPm : n - 2 ∈ P
      · rw [ite_eq_left hPm]
        exact key n 1 (by omega) hnP h1Q
      · exact absurd (hi hPm hQm) hV

/-- **The induction of Theorem 1.5.** Under the recursion of Lemma 9.8 (the named input `KSRec`), every pair in
`EK(n,k)`, and for `n ≥ 2k + 2` every pair in `EB(n,k)`, is almost-interlacing; in particular its two sets are disjoint
elements of `V(n,k)`. -/
theorem qg_sub_xg {EK EB : ℕ → ℕ → Set (Finset ℕ × Finset ℕ)} (hrec : KSRec EK EB) :
    ∀ n k, 1 ≤ k → 2 * k + 1 ≤ n → (∀ p ∈ EK n k, AlmostInter n k p.1 p.2) ∧
      (2 * k + 2 ≤ n → ∀ p ∈ EB n k, AlmostInter n k p.1 p.2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro k hk hn
  have hEB : 2 * k + 2 ≤ n → ∀ p ∈ EB n k, AlmostInter n k p.1 p.2 := by
    intro hn2 p hp
    by_cases hk1 : k = 1
    · subst hk1
      rcases hrec.one n (by omega) p hp with h | ⟨b, hb1, hb2, rfl⟩
      · have h' := almostInter_succ ((ih (n - 1) (by omega) 1 le_rfl (by omega)).1 p h)
        rw [show n - 1 + 1 = n by omega] at h'
        exact h'
      · apply almostInter_one
        show IsPair n 1 {n} {b}
        refine ⟨⟨?_, Finset.card_singleton _, ?_, ?_⟩, ⟨?_, Finset.card_singleton _, ?_, ?_⟩, ?_⟩
        · intro x hx
          rw [Finset.mem_singleton] at hx
          omega
        · intro x hx hx1
          rw [Finset.mem_singleton] at hx hx1
          omega
        · rintro ⟨-, h1⟩
          rw [Finset.mem_singleton] at h1
          omega
        · intro x hx
          rw [Finset.mem_singleton] at hx
          omega
        · intro x hx hx1
          rw [Finset.mem_singleton] at hx hx1
          omega
        · rintro ⟨h1, -⟩
          rw [Finset.mem_singleton] at h1
          omega
        · rw [Finset.disjoint_singleton]
          omega
    · have hk2 : 2 ≤ k := by omega
      rcases hrec.step n k hk2 hn2 p hp with h | ⟨C, B, hCB, rfl⟩ | ⟨C, Z, hCZ, hZ, rfl⟩ | ⟨P, Q, hPQ, rfl⟩
      · have h' := almostInter_succ ((ih (n - 1) (by omega) k hk (by omega)).1 p h)
        rw [show n - 1 + 1 = n by omega] at h'
        exact h'
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have hAI := (ih m (by omega) k hk (by omega)).1 _ hCB
        exact L2 hk2 (by omega) hAI
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have hAI := (ih m (by omega) k hk (by omega)).1 _ hCZ
        have h3 := cor_L3 hk2 (by omega) hAI (by rw [show m - 1 = m + 1 - 2 by omega]; exact hZ)
        rw [show m + 1 - 1 = m by omega]
        exact h3
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        have hPQ' : (P, Q) ∈ EB m (k - 1) := by
          rw [show m + 2 - 2 = m by omega] at hPQ
          exact hPQ
        have hAI := (ih m (by omega) (k - 1) (by omega) (by omega)).2 (by omega) _ hPQ'
        have hBall : ∀ q ∈ EB (m + 2 - 2) (k - 1), IsPair (m + 2 - 2) (k - 1) q.1 q.2 := by
          rw [show m + 2 - 2 = m by omega]
          exact fun q hq => ((ih m (by omega) (k - 1) (by omega) (by omega)).2 (by omega) q hq).1
        have hKall : ∀ q ∈ EK (m + 2 - 3) (k - 1), IsPair (m + 2 - 3) (k - 1) q.1 q.2 := by
          rw [show m + 2 - 3 = m - 1 by omega]
          exact fun q hq => ((ih (m - 1) (by omega) (k - 1) (by omega) (by omega)).1 q hq).1
        obtain ⟨hG1, hG2, hdj⟩ := disj hrec hk2 (by omega) hBall hKall hPQ
        obtain ⟨b, hb, hgb⟩ : ∃ b, (b = m + 1 ∨ b = m + 2) ∧ g' (m + 2) (k - 1) P = g b P := by
          unfold g'
          split_ifs
          · exact ⟨m + 1, Or.inl rfl, by rw [show m + 2 - 1 = m + 1 by omega]⟩
          · exact ⟨m + 2, Or.inr rfl, rfl⟩
        rw [hgb] at hG2 hdj
        show AlmostInter (m + 2) k (g (m + 2) Q) (g' (m + 2) (k - 1) P)
        rw [hgb]
        exact L4 hk2 (by omega) hAI (Or.inr rfl) hb hG1 hG2 hdj
  refine ⟨?_, hEB⟩
  intro p hp
  by_cases hn1 : n = 2 * k + 1
  · subst hn1
    obtain ⟨j, hj1, hj2, h | h⟩ := hrec.base k hk p hp
    · rw [h]
      exact almostInter_odd hk (I_pair hj1 hj2)
    · rw [h]
      exact almostInter_symm (almostInter_odd hk (I_pair hj1 hj2))
  · rcases hrec.swap n k hk (by omega) p hp with h | h
    · exact hEB (by omega) p h
    · exact almostInter_symm (hEB (by omega) _ h)

end SGCrit.QGXG
