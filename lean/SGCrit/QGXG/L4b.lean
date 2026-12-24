import SGCrit.QGXG.L4a

/-!
# Section 9: Lemma 9.7

Let `n = m + 2 ≥ 2k + 2`, let `(P, Q)` be an almost-interlacing pair of `(k - 1)`-sets in `C_m`, and let
`a, b ∈ {m + 1, m + 2}`. If `G_1 = g_a(Q)` and `G_2 = g_b(P)` are disjoint elements of `V(m + 2, k)`, then
`(G_1, G_2)` is almost-interlacing in `C_{m+2}`. This file has the common setup (`L4Setup`, `l4_setup`) and two helper
lemmas; the cases and Lemma 9.7 itself are in `SGCrit.QGXG.L4c`.
-/

namespace SGCrit.QGXG

theorem g_eq (a : ℕ) (Y : Finset ℕ) : g a Y = insert (if a - 2 ∈ Y then 1 else a) (shift Y) := by
  unfold g
  split_ifs <;> rfl

theorem F_const_of_points {G1 G2 : Finset ℕ} {L' : List (ℕ × ℕ)} {S : Finset ℕ} {x y c0 : ℕ}
    (hS' : G1 ∪ G2 = insert x (insert y (shift S)))
    (hsh : ∀ z ∈ S, F G1 G2 L' (z + 1) % 2 = c0)
    (hx : F G1 G2 L' x % 2 = c0) (hy : F G1 G2 L' y % 2 = c0) :
    ∀ u ∈ G1 ∪ G2, ∀ v ∈ G1 ∪ G2, F G1 G2 L' u % 2 = F G1 G2 L' v % 2 := by
  have key : ∀ u ∈ G1 ∪ G2, F G1 G2 L' u % 2 = c0 := by
    intro u hu
    rw [hS'] at hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hx
    · rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hy
      · obtain ⟨z, hz, rfl⟩ := mem_shift.mp hu
        exact hsh z hz
  intro u hu v hv
  rw [key u hu, key v hv]

theorem F_cons (A B : Finset ℕ) (L : List (ℕ × ℕ)) (c d w : ℕ) :
    F A B ((c, d) :: L) w = F A B L w + (if d ≤ w then 1 else 0) + (if w ≤ c then 1 else 0) := by
  unfold F
  rw [cD_cons, cC_cons]
  omega

/-- The common setup of Lemma 9.7: the alternator of `(P, Q)`, the invariant of `(Q, P)`, the bounds on the `d_i`
and the largest element `ℓ` of `P ∪ Q`. -/
structure L4Setup (m k : ℕ) (P Q : Finset ℕ) (L : List (ℕ × ℕ)) (ℓ : ℕ) : Prop where
  pair : IsPair m (k - 1) P Q
  cs : CS m (k - 1) P Q L
  FQP : ∀ u ∈ Q ∪ P, ∀ v ∈ Q ∪ P, F Q P L u % 2 = F Q P L v % 2
  dm : ∀ q ∈ L, q.2 + 2 ≤ m
  ℓS : ℓ ∈ Q ∪ P
  ℓle : ∀ s ∈ Q ∪ P, s ≤ ℓ
  ℓm : ℓ ≤ m
  pos : ∀ s ∈ Q ∪ P, 1 ≤ s
  card : (Q ∪ P).card = 2 * (k - 1)
  Fℓ : F Q P L ℓ = ind Q ℓ + L.length + 2 * (k - 1)

theorem l4_setup {m k : ℕ} (hk : 2 ≤ k) {P Q : Finset ℕ} {L : List (ℕ × ℕ)} (hp : IsPair m (k - 1) P Q)
    (hcs : CS m (k - 1) P Q L) (halt : AltOK P Q L) : L4Setup m k P Q L ((Q ∪ P).sup id) := by
  have hFPQ := (altOK_iff_F hp hcs).mp halt
  have hdj : Disjoint P Q := hp.2.2
  have hPr : ∀ z ∈ P, 1 ≤ z ∧ z ≤ m := hp.1.1
  have hQr : ∀ z ∈ Q, 1 ≤ z ∧ z ≤ m := hp.2.1.1
  have hcardS : (Q ∪ P).card = 2 * (k - 1) := by
    rw [Finset.union_comm]
    exact hp.card_union
  have hFQP : ∀ u ∈ Q ∪ P, ∀ v ∈ Q ∪ P, F Q P L u % 2 = F Q P L v % 2 := by
    intro u hu v hv
    have hu' : u ∈ P ∪ Q := by
      rw [Finset.union_comm]
      exact hu
    have hv' : v ∈ P ∪ Q := by
      rw [Finset.union_comm]
      exact hv
    have h1 := F_symm (L := L) hdj hu'
    have h2 := F_symm (L := L) hdj hv'
    have h3 := hFPQ u hu' v hv'
    omega
  have hdm : ∀ q ∈ L, q.2 + 2 ≤ m := by
    intro q hq
    obtain ⟨p', hp'P, hqp'⟩ := (profile hp hcs hq).1
    obtain ⟨q', hq'Q, hqq'⟩ := (profile hp hcs hq).2.1
    obtain ⟨n1, n2, n3, n4⟩ := hcs.notin q hq
    have h1 : q.2 ≠ p' := fun h => n3 (h ▸ hp'P)
    have h2 : q.2 ≠ q' := fun h => n4 (h ▸ hq'Q)
    have h3 : p' ≠ q' := fun h => Finset.disjoint_left.mp hdj hp'P (h ▸ hq'Q)
    have := (hPr p' hp'P).2
    have := (hQr q' hq'Q).2
    omega
  have hpos : ∀ s ∈ Q ∪ P, 1 ≤ s := by
    intro s hs
    rcases Finset.mem_union.mp hs with h | h
    · exact (hQr s h).1
    · exact (hPr s h).1
  have hSne : (Q ∪ P).Nonempty := by
    rw [← Finset.card_pos, hcardS]
    omega
  obtain ⟨hℓS, hℓle⟩ := sup_facts hSne
  have hℓm : (Q ∪ P).sup id ≤ m := by
    rcases Finset.mem_union.mp hℓS with h | h
    · exact (hQr _ h).2
    · exact (hPr _ h).2
  have hdl : ∀ q ∈ L, q.2 < (Q ∪ P).sup id := by
    intro q hq
    obtain ⟨p', hp'P, hqp'⟩ := (profile hp hcs hq).1
    have := hℓle p' (Finset.mem_union_right _ hp'P)
    have h2 := (hcs.notin q hq).2.2.1
    have : q.2 ≠ p' := fun h => h2 (h ▸ hp'P)
    omega
  have hcl : ∀ q ∈ L, q.1 < (Q ∪ P).sup id := fun q hq => lt_trans (hcs.lt q hq) (hdl q hq)
  have hFℓ : F Q P L ((Q ∪ P).sup id) = ind Q ((Q ∪ P).sup id) + L.length + 2 * (k - 1) := by
    unfold F
    rw [cD_all (fun q hq => le_of_lt (hdl q hq)), cC_none (fun q hq => hcl q hq), rk_max hℓle, hcardS]
    omega
  exact ⟨hp, hcs, hFQP, hdm, hℓS, hℓle, hℓm, hpos, hcardS, hFℓ⟩

end SGCrit.QGXG
