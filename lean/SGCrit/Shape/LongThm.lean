import SGCrit.SpecM
import SGCrit.Shape.LongCol
import SGCrit.Shape.Word
import SGCrit.Fan.Thms

/-!
# Isolated positions outside `V ∪ W` and a long component

Proofs of the statements of `SGCrit.SpecM`. Let `VW` be an interlacing edge of `SG(n,k)`, `d = n - 2k`, such that no two elements of
`D = [n] \ (V ∪ W)` are cyclically consecutive.

* `long_colouring`: if `V ∪ W` contains `d + 2` cyclically consecutive positions, then `SG(n,k) - VW` has a proper colouring with `d + 1`
  colours: after a rotation and an exchange of the ends the edge is an `LEdge`, and the colouring is the one of `SGCrit.Shape.LongCol`.
* `isolated_colouring`: if `2k > d(d + 1)`, some entry of the word of the edge is at least `d + 2` (`exists_long`), so `V ∪ W` contains
  `d + 2` consecutive positions (`hasArc_of_large`).
* `long_critical`, `isolated_critical`: with `χ(SG(n,k)) = n - 2k + 2` the edge is critical. These are Theorem 4.2 and Corollary 4.3 of
  version 8 of the note.
-/

namespace SGCrit.Shape

variable {n k : ℕ}

/-- The colouring of an `LEdge`, as a colouring of `SG(n,k) - VW` with `n - 2k + 1` colours. -/
theorem LEdge.colorable (E : LEdge n k) (V W : SGVert n k) (hEV : E.V = V.1) (hEW : E.W = W.1) :
    ((SG n k).deleteEdges {s(V, W)}).Colorable (n - 2 * k + 1) := by
  obtain ⟨col, hcolD, hcol⟩ := E.exists_colouring
  -- the colours: `s` and the elements of `D`
  let D : Finset (Fin n) := Finset.univ \ (E.V ∪ E.W)
  have hD : ∀ U : Finset (Fin n), ∀ c ∈ col U, c ∈ D := by
    intro U c hc
    have hcD := hcolD U c hc
    simp only [D, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and]
    rintro (h | h)
    · exact hcD.1 h
    · exact hcD.2 h
  have hDcard : D.card = n - 2 * k := by
    simp only [D]
    rw [Finset.card_sdiff, Finset.inter_univ, E.card_VW, Finset.card_univ, Fintype.card_fin]
  have hcard : Fintype.card (Option D) = n - 2 * k + 1 := by
    rw [Fintype.card_option, Fintype.card_coe, hDcard]
  rw [← hcard]
  refine (SimpleGraph.Coloring.mk (fun U => (col U.1).pmap (fun c hc => (⟨c, hc⟩ : D)) (hD _)) ?_).colorable
  intro U U' hUU'
  rw [SimpleGraph.deleteEdges_adj] at hUU'
  obtain ⟨⟨hne, hd⟩, hnot⟩ := hUU'
  have hnot' : s(U, U') ≠ s(V, W) := fun h => hnot (Set.mem_singleton_iff.mpr h)
  intro h
  have h' := pmap_subtype_inj _ _ h
  refine hcol _ _ U.2.2 U'.2.2 U.2.1 U'.2.1 hd ?_ ?_ h'
  · rintro ⟨h1, h2⟩
    exact hnot' (by rw [show U = V from Subtype.ext (h1.trans hEV), show U' = W from Subtype.ext (h2.trans hEW)])
  · rintro ⟨h1, h2⟩
    exact hnot' (by rw [show U = W from Subtype.ext (h1.trans hEW), show U' = V from Subtype.ext (h2.trans hEV), Sym2.eq_swap])

/-- If no two positions outside `V ∪ W` are cyclically consecutive and `V ∪ W` contains `n - 2k + 2` consecutive positions, then
`SG(n,k) - VW` has a proper colouring with `n - 2k + 1` colours, for an interlacing edge `VW`. -/
theorem long_colouring : stmt_long_colouring := by
  intro n k V W hadj hil hD hrun
  obtain ⟨x, hx'⟩ := hrun
  have hx : ∀ j, j < n - 2 * k + 2 → rot j x ∈ V.1 ∪ W.1 := hx'
  have hk := card_pos_of_adj hadj
  have hxn := x.isLt
  have hn : 0 < n := by omega
  obtain ⟨r, hr⟩ : ∃ r, r = n - x.val := ⟨_, rfl⟩
  have hrot0 : rot r x = ⟨0, hn⟩ := by
    apply Fin.ext
    show (x.val + r) % n = 0
    rw [show x.val + r = n by omega, Nat.mod_self]
  have key : ∀ V W : SGVert n k, (SG n k).Adj V W → Interlacing V.1 W.1 → IsolatedD V.1 W.1 →
      (∀ j, j < n - 2 * k + 2 → rot j x ∈ V.1 ∪ W.1) → x ∈ V.1 →
      ((SG n k).deleteEdges {s(V, W)}).Colorable (n - 2 * k + 1) := by
    intro V W hadj hil hD hx hxV
    apply colorable_of_rot r
    refine LEdge.colorable
      { V := rotSet r V.1
        W := rotSet r W.1
        indV := V.2.2.rotSet r
        indW := W.2.2.rotSet r
        cardV := (card_rotSet _ _).trans V.2.1
        cardW := (card_rotSet _ _).trans W.2.1
        disj := disjoint_rotSet.mpr hadj.2
        npos := hn
        zero_mem := by
          rw [← hrot0]
          exact rot_mem_rotSet.mpr hxV
        nbrs := ?_
        long := ?_ } (rotV r V) (rotV r W) rfl rfl
    · intro c hcV hcW
      obtain ⟨c', rfl⟩ := rot_surjective r c
      rw [rot_mem_rotSet] at hcV hcW
      have hc' : c' ∉ V.1 ∪ W.1 := fun h => (Finset.mem_union.mp h).elim hcV hcW
      have hn3 : 3 ≤ n := by
        have h1 : (insert c' (V.1 ∪ W.1)).card ≤ n := by
          have h2 := Finset.card_le_univ (insert c' (V.1 ∪ W.1))
          rwa [Fintype.card_fin] at h2
        rw [Finset.card_insert_of_notMem hc', Finset.card_union_of_disjoint hadj.2, V.2.1, W.2.1] at h1
        omega
      have hs := hD c' hc'
      have hp : cycPred c' ∈ V.1 ∪ W.1 := by
        by_contra h
        have h1 := hD _ h
        rw [cycSucc_cycPred] at h1
        exact hc' h1
      have halt := hil.alt_nbr hn3 hc' hs
      have e1 : cycPred (rot r c') = rot r (cycPred c') := by
        apply cycSucc_injective
        rw [cycSucc_cycPred, ← rot_cycSucc, cycSucc_cycPred]
      rw [e1, ← rot_cycSucc, rot_mem_rotSet, rot_mem_rotSet, rot_mem_rotSet, rot_mem_rotSet]
      rcases Finset.mem_union.mp hp with h | h
      · exact Or.inr ⟨h, halt.1 h⟩
      · exact Or.inl ⟨h, halt.2 h⟩
    · intro y hy
      have hyn := y.isLt
      have e : y = rot r (rot y.val x) := by
        apply Fin.ext
        show y.val = ((x.val + y.val) % n + r) % n
        rw [Nat.mod_add_mod, show x.val + y.val + r = y.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hyn]
      have h1 := Finset.mem_union.mp (hx y.val hy)
      rw [e, rot_mem_rotSet, rot_mem_rotSet]
      exact h1
  have hx0 : x ∈ V.1 ∪ W.1 := by
    have h1 := hx 0 (by omega)
    rwa [show rot 0 x = x from Fin.ext (by show (x.val + 0) % n = x.val; rw [Nat.add_zero, Nat.mod_eq_of_lt hxn])] at h1
  rcases Finset.mem_union.mp hx0 with h | h
  · exact key V W hadj hil hD hx h
  · have h1 := key W V hadj.symm ⟨hil.2, hil.1⟩ (fun c hc => by
      rw [Finset.union_comm] at hc ⊢
      exact hD c hc) (fun j hj => by
      rw [Finset.union_comm]
      exact hx j hj) h
    rwa [Sym2.eq_swap] at h1

/-- If `2k > d(t - 1)`, then `V ∪ W` contains `t` consecutive positions, for every edge `VW` of `SG(2k+d,k)`, `d ≥ 1`. -/
theorem hasArc_of_large {d t : ℕ} (hd : 1 ≤ d) (hn : n = 2 * k + d) (h : d * (t - 1) < 2 * k) (V W : SGVert n k)
    (hdisj : Disjoint V.1 W.1) : HasArc t V.1 W.1 := by
  obtain ⟨r, a, h1, h2, h3, h4⟩ := word_of_edge hd hn V W hdisj
  obtain ⟨x, hx, hxt⟩ := exists_long (t := t) h1 (by omega)
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hx
  rw [len_append, len_cons] at h3
  obtain ⟨y, hy⟩ := rot_surjective r (⟨len p, by omega⟩ : Fin n)
  refine ⟨y, fun j hj => ?_⟩
  have e : rot r (rot j y) = ⟨len p + j, by omega⟩ := by
    rw [rot_rot, Nat.add_comm, ← rot_rot, hy]
    apply Fin.ext
    show (len p + j) % n = len p + j
    exact Nat.mod_eq_of_lt (by omega)
  have h5 : bit (p ++ x :: q) (len p + j) = true := by
    rw [bit_append, ite_eq_right (by omega), Nat.add_sub_cancel_left]
    exact bit_lt (by omega)
  have h6 := (h4 ⟨len p + j, by omega⟩).mpr h5
  rw [← e] at h6
  exact Finset.mem_union.mpr (h6.imp rot_mem_rotSet.mp rot_mem_rotSet.mp)

/-- For `d ≥ 1`, `2k > d(d + 1)` and every interlacing edge `VW` of `SG(2k+d,k)` such that no two positions outside `V ∪ W` are cyclically
consecutive, `SG(2k+d,k) - VW` has a proper colouring with `d + 1` colours. -/
theorem isolated_colouring : stmt_isolated_colouring := by
  intro d k hd hk V W hadj hil hD
  have h1 := hasArc_of_large (t := d + 2) hd rfl (by rw [show d + 2 - 1 = d + 1 by omega]; exact hk) V W hadj.2
  have h2 := long_colouring _ _ V W hadj hil hD (by rw [show 2 * k + d - 2 * k + 2 = d + 2 by omega]; exact h1)
  rwa [show 2 * k + d - 2 * k + 1 = d + 1 by omega] at h2

/-- A colouring of `SG(n,k) - VW` with `n - 2k + 1` colours makes the edge `VW` critical. -/
theorem critical_of_colouring {n k : ℕ} {V W : SGVert n k} (hadj : (SG n k).Adj V W)
    (hcol : ((SG n k).deleteEdges {s(V, W)}).Colorable (n - 2 * k + 1)) : IsCriticalEdge (SG n k) s(V, W) := by
  have hLS := SGCrit.Fan.premise_LS_of_adj hadj
  unfold IsCriticalEdge
  exact lt_of_le_of_lt hcol.chromaticNumber_le (not_le.mp fun h => hLS (SimpleGraph.chromaticNumber_le_iff_colorable.mp h))

/-- **An interlacing edge with isolated positions outside `V ∪ W` and a long component is critical.** -/
theorem long_critical : stmt_long := fun n k V W hadj hil hD hrun =>
  critical_of_colouring hadj (long_colouring n k V W hadj hil hD hrun)

/-- **For `k > d(d + 1)/2`, every interlacing edge with isolated positions outside `V ∪ W` is critical.** -/
theorem isolated_critical : stmt_isolated := fun d k hd hk V W hadj hil hD =>
  critical_of_colouring hadj (by
    rw [show 2 * k + d - 2 * k + 1 = d + 1 by omega]
    exact isolated_colouring d k hd hk V W hadj hil hD)

end SGCrit.Shape
