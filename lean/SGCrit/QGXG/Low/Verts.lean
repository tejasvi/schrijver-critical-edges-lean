import SGCrit.QGXG.CoreDown

/-!
# The vertex maps of the recursion

The recursion for the chains of `SGCrit.QGXG.Low.Rec` uses, for the step from `C_{m+1}` and `C_{m+2}` to `C_{m+3}` (that is,
`n = m + 3`), the following maps of vertices (Section 9 of the note; [KS17, Section 4]).

* `al m A = cl(A, n)`, for the black vertices `A` of the sphere of level `n - 1`;
* `be m K B = cl(B, n - 1)` if `B ∈ V(n - 2, K)`, and `B` otherwise, for the white vertices of this sphere;
* `g (m + 3)` and `gw m k`, the maps `g_n` and `g'` for the ball of level `n - 2`: `gw m k P = g_{n-1}(P)` if
  `P ∈ V(n - 3, k)`, and `g_n(P)` otherwise.

The identities `al_al`, …, `be_gw` say what the maps of the step `n` do with the images under the maps of the step `n - 1`. The
closure lemmas `up_pair`, `al_pair`, `al_be_pair` and `inner_pair` say that the new pairs are almost-interlacing; they follow
from Lemmas 9.3, 9.4, 9.7 and Corollary 9.6 of the note.
-/

namespace SGCrit.QGXG.Low

/-- `cl(A, n)`, for `n = m + 3`. -/
def al (m : ℕ) (A : Finset ℕ) : Finset ℕ := cl A (m + 3)

open Classical in
/-- `cl(B, n - 1)` if `B ∈ V(n - 2, K)`, and `B` otherwise, for `n = m + 3`. -/
noncomputable def be (m K : ℕ) (B : Finset ℕ) : Finset ℕ := if IsV (m + 1) K B then cl B (m + 2) else B

open Classical in
/-- The map `g'` for `n = m + 3`: `g_{n-1}(P)` if `P ∈ V(n - 3, k)`, and `g_n(P)` otherwise. -/
noncomputable def gw (m k : ℕ) (P : Finset ℕ) : Finset ℕ := if IsV m k P then g (m + 2) P else g (m + 3) P

/-- `gw` is the map `g'` of the recursion of Lemma 9.8 (`SGCrit.QGXG.KSRec`), for `n = m + 3`. -/
theorem gw_eq (m k : ℕ) (P : Finset ℕ) : gw m k P = g' (m + 3) k P := rfl

theorem be_pos {m K : ℕ} {B : Finset ℕ} (h : IsV (m + 1) K B) : be m K B = cl B (m + 2) := by
  unfold be
  exact ite_eq_left h

theorem be_neg {m K : ℕ} {B : Finset ℕ} (h : ¬ IsV (m + 1) K B) : be m K B = B := by
  unfold be
  exact ite_eq_right h

theorem gw_pos {m k : ℕ} {P : Finset ℕ} (h : IsV m k P) : gw m k P = g (m + 2) P := by
  unfold gw
  exact ite_eq_left h

theorem gw_neg {m k : ℕ} {P : Finset ℕ} (h : ¬ IsV m k P) : gw m k P = g (m + 3) P := by
  unfold gw
  exact ite_eq_right h

/-! ### Cores -/

theorem core_insert {S : Finset ℕ} {M : ℕ} (hM : 2 ≤ M) (hS : ∀ z ∈ S, 2 ≤ z ∧ z < M) : core (insert M S) = S := by
  have h1 : 1 ∉ insert M S := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · omega
    · have := (hS 1 h).1
      omega
  have hsup : (insert M S).sup id = M := by
    apply le_antisymm
    · refine Finset.sup_le fun z hz => ?_
      show z ≤ M
      rcases Finset.mem_insert.mp hz with h | hz
      · omega
      · have := (hS z hz).2
        omega
    · exact Finset.le_sup (f := id) (Finset.mem_insert_self M S)
  have hMS : M ∉ S := fun h => by
    have := (hS M h).2
    omega
  unfold core
  rw [ite_eq_right h1, hsup, Finset.erase_insert hMS]

theorem core_insert_one {S : Finset ℕ} (hS : ∀ z ∈ S, 2 ≤ z) : core (insert 1 S) = S := by
  have h1S : 1 ∉ S := fun h => by
    have := hS 1 h
    omega
  unfold core
  rw [ite_eq_left (Finset.mem_insert_self 1 S), Finset.erase_insert h1S]

theorem cl_cl {n K M : ℕ} {x : Finset ℕ} (hx : IsV n K x) (hn : n ≤ M) (hM : 2 ≤ M) (M' : ℕ) :
    cl (cl x M) M' = cl x M' := by
  have h : core (cl x M) = core x := core_insert hM (fun z hz => by
    have := core_range hx z hz
    omega)
  show insert M' (core (cl x M)) = insert M' (core x)
  rw [h]

theorem shift_range {m : ℕ} {Y : Finset ℕ} (hY : ∀ y ∈ Y, 1 ≤ y ∧ y ≤ m) : ∀ z ∈ shift Y, 2 ≤ z ∧ z ≤ m + 1 := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := mem_shift.mp hz
  have := hY y hy
  omega

theorem core_g {m : ℕ} {Y : Finset ℕ} (hY : ∀ y ∈ Y, 1 ≤ y ∧ y ≤ m) : core (g (m + 2) Y) = shift Y := by
  have h := shift_range hY
  unfold g
  split_ifs
  · exact core_insert_one (fun z hz => (h z hz).1)
  · exact core_insert (by omega) (fun z hz => by
      have := h z hz
      omega)

theorem cl_g {m : ℕ} {Y : Finset ℕ} (hY : ∀ y ∈ Y, 1 ≤ y ∧ y ≤ m) (M : ℕ) : cl (g (m + 2) Y) M = insert M (shift Y) := by
  show insert M (core (g (m + 2) Y)) = _
  rw [core_g hY]

theorem g_top {M : ℕ} {Y : Finset ℕ} (h : M ∉ Y) : g (M + 2) Y = insert (M + 2) (shift Y) := by
  unfold g
  exact ite_eq_right h

theorem g_bot {M : ℕ} {Y : Finset ℕ} (h : M ∈ Y) : g (M + 2) Y = insert 1 (shift Y) := by
  unfold g
  exact ite_eq_left h

theorem isV_empty (n : ℕ) : IsV n 0 ∅ := by
  refine ⟨fun x hx => absurd hx (Finset.notMem_empty x), Finset.card_empty, fun x hx => absurd hx (Finset.notMem_empty x), ?_⟩
  exact fun h => Finset.notMem_empty _ h.1

/-- `g_{m+2}` maps `V(m, k)` into `V(m + 2, k + 1)`. -/
theorem isV_g {m k : ℕ} {Y : Finset ℕ} (hY : IsV m k Y) : IsV (m + 2) (k + 1) (g (m + 2) Y) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have hE : Y = ∅ := Finset.eq_empty_of_forall_notMem (fun y hy => by
      have := hY.1 y hy
      omega)
    subst hE
    have hk : k = 0 := hY.2.1.symm.trans Finset.card_empty
    subst hk
    unfold IsV
    decide
  · exact g_isV (m := m + 2) (by omega) hY

/-- `g_{m+3}(Y)` is never a vertex of `SG(m+2,K)`. -/
theorem g_not_isV (m K : ℕ) (Y : Finset ℕ) : ¬ IsV (m + 2) K (g (m + 3) Y) := by
  intro h
  by_cases hY : m + 1 ∈ Y
  · rw [g_bot (M := m + 1) hY] at h
    exact h.2.2.2 ⟨Finset.mem_insert_of_mem (succ_mem_shift.mpr hY), Finset.mem_insert_self _ _⟩
  · rw [g_top (M := m + 1) hY] at h
    have := (h.1 (m + 1 + 2) (Finset.mem_insert_self _ _)).2
    omega

theorem not_isV_top {n K : ℕ} {X : Finset ℕ} (h : n + 1 ∈ X) : ¬ IsV n K X := fun hX => by
  have := (hX.1 _ h).2
  omega

/-! ### The maps of two consecutive steps -/

section Step

variable {m K : ℕ} {x : Finset ℕ}

theorem isV_cl {n : ℕ} (hK : 1 ≤ K) (hn : 1 ≤ n) (hx : IsV n K x) : IsV (n + 1) K (cl x (n + 1)) := by
  have hr := core_range hx
  have h1 : 1 ∉ core x := one_notMem_core x
  have hn1 : n + 1 ∉ core x := fun h => by
    have := hr _ h
    omega
  show IsV (n + 1) K (insert (n + 1) (core x))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with h | h
    · omega
    · have := hr z h
      omega
  · rw [Finset.card_insert_of_notMem hn1, card_core hx hK]
    omega
  · intro z hz hz1
    rcases Finset.mem_insert.mp hz with h | h
    · rcases Finset.mem_insert.mp hz1 with h2 | h2
      · omega
      · have := hr _ h2
        omega
    · rcases Finset.mem_insert.mp hz1 with h2 | h2
      · have := hr z h
        omega
      · exact hx.2.2.1 z (core_subset x h) (core_subset x h2)
  · rintro ⟨-, h⟩
    rcases Finset.mem_insert.mp h with h | h
    · omega
    · exact h1 h

theorem al_al (hx : IsV (m + 2) K x) : al (m + 1) (al m x) = al (m + 1) x := cl_cl hx (by omega) (by omega) _

theorem be_al (hx : IsV (m + 2) K x) : be (m + 1) K (al m x) = be (m + 1) K x := by
  have h : ¬ IsV (m + 1 + 1) K (al m x) := not_isV_top (n := m + 2) (Finset.mem_insert_self _ _)
  rw [be_neg h, be_pos hx]
  rfl

theorem al_be : al (m + 1) (be m K x) = al (m + 1) x := by
  by_cases h : IsV (m + 1) K x
  · rw [be_pos h]
    exact cl_cl h (by omega) (by omega) _
  · rw [be_neg h]

theorem be_be (hK : 1 ≤ K) (hx : IsV (m + 2) K x) : be (m + 1) K (be m K x) = be (m + 1) K x := by
  by_cases h : IsV (m + 1) K x
  · have h2 : IsV (m + 1 + 1) K (cl x (m + 2)) := isV_cl hK (by omega) h
    rw [be_pos h, be_pos h2, be_pos hx]
    exact cl_cl h (by omega) (by omega) _
  · rw [be_neg h]

end Step

section Inner

variable {m k : ℕ} {p : Finset ℕ}

theorem al_g (hp : IsV (m + 1) k p) : al (m + 1) (g (m + 3) p) = g (m + 4) p := by
  have h : m + 2 ∉ p := fun h => by
    have := (hp.1 _ h).2
    omega
  rw [g_top (M := m + 2) h]
  exact cl_g (m := m + 1) hp.1 (m + 4)

theorem al_gw (hp : IsV (m + 1) k p) : al (m + 1) (gw m k p) = g (m + 4) p := by
  by_cases hm : IsV m k p
  · have h : m + 2 ∉ p := fun h => by
      have := (hp.1 _ h).2
      omega
    rw [gw_pos hm, g_top (M := m + 2) h]
    exact cl_g (m := m) hm.1 (m + 4)
  · rw [gw_neg hm]
    exact al_g hp

theorem be_g (hp : IsV (m + 1) k p) : be (m + 1) (k + 1) (g (m + 3) p) = gw (m + 1) k p := by
  rw [be_neg (g_not_isV m (k + 1) p), gw_pos hp]

theorem be_gw (hp : IsV (m + 1) k p) : be (m + 1) (k + 1) (gw m k p) = gw (m + 1) k p := by
  by_cases hm : IsV m k p
  · have h : m + 1 ∉ p := fun h => by
      have := (hm.1 _ h).2
      omega
    rw [gw_pos hm, be_pos (m := m + 1) (isV_g hm), gw_pos hp]
    rw [g_top (M := m + 1) h]
    exact cl_g (m := m) hm.1 (m + 3)
  · rw [gw_neg hm]
    exact be_g hp

end Inner

/-! ### The new pairs are almost-interlacing -/

section Pairs

variable {m k K : ℕ} {x y : Finset ℕ}

theorem not_top_of {n : ℕ} (hy : IsV n K y) : n + 1 ∉ y := fun h => by
  have := (hy.1 _ h).2
  omega

/-- A pair of the sphere of level `n - 1` (`n = m + 3`). -/
theorem up_pair (h : AlmostInter (m + 2) K x y) :
    AlmostInter (m + 3) K x y ∧ (m + 3 ∈ y ↔ 1 ∈ x ∧ m + 2 ∈ x) := by
  refine ⟨almostInter_succ h, fun h1 => absurd h1 (not_top_of h.1.2.1), fun h1 => absurd ⟨h1.2, h1.1⟩ h.1.1.2.2.2⟩

theorem one_notMem_cl (M : ℕ) (hM : 2 ≤ M) (x : Finset ℕ) : 1 ∉ cl x M := by
  intro h
  rcases Finset.mem_insert.mp h with h | h
  · omega
  · exact one_notMem_core x h

theorem pair_cl {n : ℕ} (hK : 1 ≤ K) (hn : 1 ≤ n) (h : IsPair n K x y) : IsPair (n + 1) K (cl x (n + 1)) y := by
  refine ⟨isV_cl hK hn h.1, h.2.1.succ, ?_⟩
  show Disjoint (insert (n + 1) (core x)) y
  rw [Finset.disjoint_insert_left]
  exact ⟨not_top_of h.2.1, Finset.disjoint_of_subset_left (core_subset x) h.2.2⟩

/-- The pairs `(cl(x, n), y)` (Lemma 9.4). -/
theorem al_pair (hK : 1 ≤ K) (hm : 2 * K + 1 ≤ m + 2) (h : AlmostInter (m + 2) K x y) :
    AlmostInter (m + 3) K (al m x) y ∧ (m + 3 ∈ y ↔ 1 ∈ al m x ∧ m + 2 ∈ al m x) := by
  refine ⟨?_, fun h1 => absurd h1 (not_top_of h.1.2.1), fun h1 => absurd h1.1 (one_notMem_cl _ (by omega) x)⟩
  rcases Nat.lt_or_ge K 2 with h2 | h2
  · obtain rfl : K = 1 := by omega
    exact almostInter_one (pair_cl (n := m + 2) le_rfl (by omega) h.1)
  · exact L2 (m := m + 2) h2 hm h

/-- The pairs `(cl(x, n), y')` with `y' = cl(y, n - 1)` if `y ∈ V(n - 2, K)`, and `y' = y` otherwise (Corollary 9.6). -/
theorem al_be_pair (hK : 1 ≤ K) (hm : 2 * K + 1 ≤ m + 2) (h : AlmostInter (m + 2) K x y) :
    AlmostInter (m + 3) K (al m x) (be m K y) ∧ (m + 3 ∈ be m K y ↔ 1 ∈ al m x ∧ m + 2 ∈ al m x) := by
  by_cases hy : IsV (m + 1) K y
  · rw [be_pos hy]
    have hyr := core_range hy
    have h3 : m + 3 ∉ cl y (m + 2) := by
      intro h1
      rcases Finset.mem_insert.mp h1 with h1 | h1
      · omega
      · have := hyr _ h1
        omega
    refine ⟨?_, fun h1 => absurd h1 h3, fun h1 => absurd h1.1 (one_notMem_cl _ (by omega) x)⟩
    rcases Nat.lt_or_ge K 2 with h2 | h2
    · obtain rfl : K = 1 := by omega
      refine almostInter_one ⟨isV_cl (n := m + 2) le_rfl (by omega) h.1.1, (isV_cl (n := m + 1) le_rfl (by omega) hy).succ, ?_⟩
      show Disjoint (insert (m + 2 + 1) (core x)) (insert (m + 2) (core y))
      rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
      refine ⟨fun h1 => h3 h1, ?_, ?_⟩
      · exact not_mem_core h.1.1
      · exact Finset.disjoint_of_subset_left (core_subset x) (Finset.disjoint_of_subset_right (core_subset y) h.1.2.2)
    · exact cor_L3 (m := m + 2) h2 hm h hy
  · rw [be_neg hy]
    exact al_pair hK hm h

/-- The pairs `(g_n(Q), g'(P))` (Lemma 9.7; for `n = 2k + 3`, the odd cycle, every pair is almost-interlacing), with the
property that the white vertex contains `n` exactly when the black one contains `1` and `n - 1`. This property of
`(P, Q)` implies that `g_n(Q)` and `g'(P)` are disjoint. -/
theorem inner_pair (hk : 1 ≤ k) (hm : 2 * k ≤ m) {P Q : Finset ℕ} (h : AlmostInter (m + 1) k P Q)
    (hi : m + 1 ∈ Q ↔ 1 ∈ P ∧ m ∈ P) :
    AlmostInter (m + 3) (k + 1) (g (m + 3) Q) (gw m k P) ∧
      (m + 3 ∈ gw m k P ↔ 1 ∈ g (m + 3) Q ∧ m + 2 ∈ g (m + 3) Q) := by
  have hP : IsV (m + 1) k P := h.1.1
  have hQ : IsV (m + 1) k Q := h.1.2.1
  have hsP := shift_range hP.1
  have hsQ := shift_range hQ.1
  have hsh : Disjoint (shift Q) (shift P) := by
    rw [Finset.disjoint_left]
    intro z hzQ hzP
    obtain ⟨a, ha, rfl⟩ := mem_shift.mp hzQ
    exact Finset.disjoint_left.mp h.1.2.2 (succ_mem_shift.mp hzP) ha
  have n1P : 1 ∉ shift P := fun h1 => by
    have := hsP _ h1
    omega
  have n1Q : 1 ∉ shift Q := fun h1 => by
    have := hsQ _ h1
    omega
  have n3P : m + 3 ∉ shift P := fun h1 => by
    have := hsP _ h1
    omega
  have n3Q : m + 3 ∉ shift Q := fun h1 => by
    have := hsQ _ h1
    omega
  have hdis : ∀ u v : ℕ, u ≠ v → u ∉ shift P → v ∉ shift Q → Disjoint (insert u (shift Q)) (insert v (shift P)) := by
    intro u v huv hu hv
    rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
    refine ⟨fun h1 => ?_, hv, hsh⟩
    rcases Finset.mem_insert.mp h1 with h1 | h1
    · exact huv h1
    · exact hu h1
  have hG1 : IsV (m + 3) (k + 1) (g (m + 3) Q) := isV_g (m := m + 1) hQ
  -- the vertex `g'(P)`, disjointness, and the second statement
  have key : IsV (m + 3) (k + 1) (gw m k P) ∧ Disjoint (g (m + 3) Q) (gw m k P) ∧
      (m + 3 ∈ gw m k P ↔ 1 ∈ g (m + 3) Q ∧ m + 2 ∈ g (m + 3) Q) := by
    by_cases hQm : m + 1 ∈ Q
    · obtain ⟨h1P, hmP⟩ := hi.mp hQm
      have hPm : m + 1 ∉ P := fun h1 => Finset.disjoint_left.mp h.1.2.2 h1 hQm
      have hV : ¬ IsV m k P := fun h1 => h1.2.2.2 ⟨hmP, h1P⟩
      rw [gw_neg hV]
      refine ⟨isV_g (m := m + 1) hP, ?_⟩
      rw [g_bot (M := m + 1) hQm, g_top (M := m + 1) hPm]
      refine ⟨hdis 1 (m + 3) (by omega) n1P n3Q, fun _ => ⟨Finset.mem_insert_self _ _, ?_⟩, fun _ => Finset.mem_insert_self _ _⟩
      exact Finset.mem_insert_of_mem (succ_mem_shift.mpr hQm)
    · have hno : ¬ (1 ∈ P ∧ m ∈ P) := fun h1 => hQm (hi.mpr h1)
      have h1G : 1 ∉ insert (m + 3) (shift Q) := by
        intro h1
        rcases Finset.mem_insert.mp h1 with h1 | h1
        · omega
        · exact n1Q h1
      by_cases hPm : m + 1 ∈ P
      · have hV : ¬ IsV m k P := not_isV_top hPm
        rw [gw_neg hV]
        refine ⟨isV_g (m := m + 1) hP, ?_⟩
        rw [g_top (M := m + 1) hQm, g_bot (M := m + 1) hPm]
        refine ⟨hdis (m + 3) 1 (by omega) n3P n1Q, fun h1 => ?_, fun h1 => absurd h1.1 h1G⟩
        rcases Finset.mem_insert.mp h1 with h1 | h1
        · omega
        · exact absurd h1 n3P
      · have hV : IsV m k P := by
          refine ⟨fun z hz => ?_, hP.2.1, hP.2.2.1, fun h1 => hno ⟨h1.2, h1.1⟩⟩
          have h1 := hP.1 z hz
          have h2 : z ≠ m + 1 := fun e => hPm (e ▸ hz)
          omega
        rw [gw_pos hV]
        refine ⟨(isV_g hV).succ, ?_⟩
        rw [g_top (M := m + 1) hQm]
        have h2Q : m + 2 ∉ shift Q := fun h1 => hQm (succ_mem_shift.mp h1)
        by_cases hmP : m ∈ P
        · rw [g_bot hmP]
          refine ⟨hdis (m + 3) 1 (by omega) n3P n1Q, fun h1 => ?_, fun h1 => absurd h1.1 h1G⟩
          rcases Finset.mem_insert.mp h1 with h1 | h1
          · omega
          · exact absurd h1 n3P
        · rw [g_top hmP]
          refine ⟨hdis (m + 3) (m + 2) (by omega) n3P h2Q, fun h1 => ?_, fun h1 => absurd h1.1 h1G⟩
          rcases Finset.mem_insert.mp h1 with h1 | h1
          · omega
          · exact absurd h1 n3P
  obtain ⟨hG2, hdj, hiff⟩ := key
  refine ⟨?_, hiff⟩
  rcases Nat.eq_or_lt_of_le hm with hm2 | hm2
  · -- the odd cycle
    obtain rfl : m = 2 * k := hm2.symm
    have hp : IsPair (2 * (k + 1) + 1) (k + 1) (g (2 * k + 3) Q) (gw (2 * k) k P) := ⟨hG1, hG2, hdj⟩
    exact almostInter_odd (by omega) hp
  · by_cases hV : IsV m k P
    · rw [gw_pos hV] at hG2 hdj ⊢
      exact L4 (m := m + 1) (k := k + 1) (by omega) (by omega) h (Or.inr rfl) (Or.inl rfl) hG1 hG2 hdj
    · rw [gw_neg hV] at hG2 hdj ⊢
      exact L4 (m := m + 1) (k := k + 1) (by omega) (by omega) h (Or.inr rfl) (Or.inr rfl) hG1 hG2 hdj

end Pairs

end SGCrit.QGXG.Low
