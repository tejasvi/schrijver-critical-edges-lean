import SGCrit.SpecI
import SGCrit.Fan.Bound
import SGCrit.FromBU
import SGCrit.Thm14All
import SGCrit.Contract
import SGCrit.Lemma61Gen
import SGCrit.Example124

/-!
# The results of the note with no named input

`schrijver : SchrijverBound` (Schrijver's lower bound for all `n ≥ 2k ≥ 2`) and `ST20_strong_all : stmt_ST20_strong_all`
(the lower bound of [ST20, Theorem 20], second part) follow from `SGCrit.Fan.not_colorable`, which has no named input.
Together with the colouring `sg_colorable` they give the chromatic numbers and `ST20_all : stmt_ST20_all` (no
non-interlacing edge of `SG(n,k)` is critical). The other statements of `SGCrit.SpecI` follow from the proofs of the
earlier versions, whose only hypotheses of this kind are `premise_LS` and `premise_ST20`.
-/

namespace SGCrit.Fan

/-- **Schrijver's bound** with no named input: `SG(n,k)` has no proper colouring with `n - 2k + 1` colours, for all
`n ≥ 2k ≥ 2`. -/
theorem schrijver : SchrijverBound := by
  rintro n k hk hn ⟨C⟩
  have hval : ∀ U W : SGVert n k, (SG n k).Adj U W → (C U).val ≠ (C W).val := fun U W h e => C.valid h (Fin.ext e)
  refine not_colorable (c := fun U => (C U).val) (fun U W hd e => ?_) (fun U W h _ => hval U W h) hk hn (fun U => ?_)
  · exfalso
    refine hval U W ⟨?_, hd⟩ e
    rintro rfl
    have h1 : U.1 = ∅ := Finset.disjoint_self_iff_empty _ |>.mp hd
    have h2 := U.2.1
    rw [h1, Finset.card_empty] at h2
    omega
  · have := (C U).isLt
    show (C U).val ≤ n - 2 * k
    omega

/-- [ST20, Theorem 20], second part, lower bound, with no named input. -/
theorem ST20_strong_all : stmt_ST20_strong_all := by
  rintro n k hk hn V₀ ⟨C⟩
  -- permute the colours so that `V₀` has the colour `0`
  let z : Fin (n - 2 * k + 1) := ⟨0, Nat.succ_pos _⟩
  have hz : (Equiv.swap (C V₀) z (C V₀)).val = 0 := congrArg Fin.val (Equiv.swap_apply_left (C V₀) z)
  have hinj : ∀ U W : SGVert n k, (Equiv.swap (C V₀) z (C U)).val = (Equiv.swap (C V₀) z (C W)).val → C U = C W :=
    fun U W h => (Equiv.swap (C V₀) z).injective (Fin.ext h)
  refine not_colorable (c := fun U => (Equiv.swap (C V₀) z (C U)).val) (fun U W hd h => ?_) (fun U W hadj hint h => ?_)
    hk hn (fun U => ?_)
  · by_contra h0
    have hU : U ≠ V₀ := by
      rintro rfl
      exact h0 hz
    have hW : W ≠ V₀ := by
      rintro rfl
      exact h0 (h.trans hz)
    have hadj : (SGminus n k V₀).Adj U W := by
      unfold SGminus
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨⟨?_, hd⟩, ?_⟩
      · rintro rfl
        have h1 : U.1 = ∅ := Finset.disjoint_self_iff_empty _ |>.mp hd
        have h2 := U.2.1
        rw [h1, Finset.card_empty] at h2
        omega
      · rintro ⟨W', hW', -⟩
        rcases Sym2.eq_iff.mp hW' with ⟨h1, -⟩ | ⟨-, h1⟩
        · exact hU h1
        · exact hW h1
    exact C.valid hadj (hinj U W h)
  · have hadj' : (SGminus n k V₀).Adj U W := by
      unfold SGminus
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨hadj, ?_⟩
      rintro ⟨W', hW', hni⟩
      rcases Sym2.eq_iff.mp hW' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2] at hint
        exact hni hint
      · rw [h1, h2] at hint
        exact hni ⟨hint.2, hint.1⟩
    exact C.valid hadj' (hinj U W h)
  · have := (Equiv.swap (C V₀) z (C U)).isLt
    show (Equiv.swap (C V₀) z (C U)).val ≤ n - 2 * k
    omega

/-- No proper colouring with `m + 1` colours, but one with `m + 2` colours: the chromatic number is `m + 2`. -/
theorem chromaticNumber_eq {α : Type*} {G : SimpleGraph α} {m : ℕ} (h1 : ¬ G.Colorable (m + 1))
    (h2 : G.Colorable (m + 2)) : G.chromaticNumber = ((m + 2 : ℕ) : ℕ∞) := by
  apply le_antisymm h2.chromaticNumber_le
  have h3 : ((m + 1 : ℕ) : ℕ∞) < G.chromaticNumber :=
    not_le.mp (fun h => h1 (SimpleGraph.chromaticNumber_le_iff_colorable.mp h))
  have e : ((m + 2 : ℕ) : ℕ∞) = ((m + 1 : ℕ) : ℕ∞) + 1 := by
    push_cast
    ring
  rw [e]
  exact (ENat.add_one_le_iff (ENat.natCast_ne_top _)).2 h3

/-- **Schrijver's theorem** with no named input. -/
theorem sg_chromatic : stmt_sg_chromatic := fun n k hk hn =>
  chromaticNumber_eq (schrijver n k hk hn) (sg_colorable n k hk hn)

/-- [ST20, Theorem 20], second part, with no named input. -/
theorem ST20_chromatic_all : stmt_ST20_chromatic_all := fun n k hk hn V₀ =>
  chromaticNumber_eq (ST20_strong_all n k hk hn V₀) ((sg_colorable n k hk hn).mono_left (SGminus_le n k V₀))

/-- An edge of `SG(n,k)` exists only if `n ≥ 2k`. -/
theorem two_mul_le_of_adj {n k : ℕ} {V W : SGVert n k} (hadj : (SG n k).Adj V W) : 2 * k ≤ n := by
  have h1 := Finset.card_le_univ (V.1 ∪ W.1)
  rw [Finset.card_union_of_disjoint hadj.2, V.2.1, W.2.1, Fintype.card_fin] at h1
  omega

/-- Schrijver's bound for `(n, k)` whenever `SG(n,k)` has an edge. -/
theorem premise_LS_of_adj {n k : ℕ} {V W : SGVert n k} (hadj : (SG n k).Adj V W) : premise_LS n k :=
  schrijver n k (card_pos_of_adj hadj) (two_mul_le_of_adj hadj)

/-- **[ST20, Theorem 20]** with no named input: no non-interlacing edge of `SG(n,k)` is critical. -/
theorem ST20_all : stmt_ST20_all := by
  intro n k V W hadj hnot hcrit
  have hk : 1 ≤ k := card_pos_of_adj hadj
  have hkn : 2 * k ≤ n := two_mul_le_of_adj hadj
  have hsub : SGminus n k V ≤ (SG n k).deleteEdges {s(V, W)} := by
    apply SimpleGraph.deleteEdges_anti
    intro e he
    rw [Set.mem_singleton_iff] at he
    exact ⟨W, he, hnot⟩
  have hnc : ¬ ((SG n k).deleteEdges {s(V, W)}).Colorable (n - 2 * k + 1) := fun h =>
    ST20_strong_all n k hk hkn V (h.mono_left hsub)
  unfold IsCriticalEdge at hcrit
  rw [chromaticNumber_eq hnc ((sg_colorable n k hk hkn).mono_left (SimpleGraph.deleteEdges_le _)),
    sg_chromatic n k hk hkn] at hcrit
  exact lt_irrefl _ hcrit

/-- **Theorem 1.1** with no named input. -/
theorem critical_all : stmt_critical_all := critical_of_SchrijverBound schrijver

/-- **Theorem 1.2** with no named input. -/
theorem thm12_all : stmt_thm12_all := fun k hk V W hadj =>
  thm12 k hk (premise_LS_of_adj hadj) (ST20_all (2 * k + 3) k) V W hadj

/-- **Theorem 1.3** with no named input. -/
theorem thm13_all : stmt_thm13_all := fun k hk V W hadj =>
  thm13 k hk (premise_LS_of_adj hadj) (ST20_all (2 * k + 4) k) V W hadj

/-- The colouring part of Theorem 1.4 gives its first sentence. -/
theorem thm14_all_of_colouring {d : ℕ} (h : stmt_thm14_colouring d) : stmt_thm14_all d := by
  intro k hk V W hadj
  constructor
  · intro hcrit
    by_contra hnot
    exact ST20_all (2 * k + d) k V W hadj hnot hcrit
  · intro hil
    have hLS := premise_LS_of_adj hadj
    unfold premise_LS at hLS
    rw [show 2 * k + d - 2 * k + 1 = d + 1 by omega] at hLS
    exact lt_of_le_of_lt (h k hk V W hadj hil).chromaticNumber_le
      (not_le.mp (fun h' => hLS (SimpleGraph.chromaticNumber_le_iff_colorable.mp h')))

/-- **Theorem 1.4**, first sentence, for `d = 5, 6, 7`, with no named input. -/
theorem thm14_all_567 : stmt_thm14_all 5 ∧ stmt_thm14_all 6 ∧ stmt_thm14_all 7 :=
  ⟨thm14_all_of_colouring thm14_colouring_5, thm14_all_of_colouring thm14_colouring_6,
    thm14_all_of_colouring thm14_colouring_7⟩

/-- Lemma 5.1, criticality, with no named input. -/
theorem lemma51_critical_all : stmt_lemma51_critical_all := fun n k V W X Y c hadj =>
  lemma51_critical n k V W X Y c (premise_LS_of_adj hadj) hadj

/-- Lemma 6.1 as stated in the note, criticality, with no named input. -/
theorem lemma61_critical_all : stmt_lemma61_critical_all := fun n k V W ι Z Y col h =>
  lemma61_gen_critical n k V W ι Z Y col (premise_LS_of_adj h.1) h

/-- Lemma 6.2 in general position, criticality, with no named input. -/
theorem lemma62_critical_all : stmt_lemma62_critical_all := fun k V W a b hadj =>
  lemma62_general_critical k V W a b (premise_LS_of_adj hadj) hadj

/-- The contraction lemma (Lemma 7.1), criticality, with no named input. -/
theorem lemmaC_all : stmt_lemmaC_all := fun n k V W x V' W' hk hn hadj =>
  lemmaC_critical n k V W x V' W' hk hn (premise_LS_of_adj hadj) hadj

/-- The example in `SG(12,4)` with no named input: the edge is critical. -/
theorem example124_all : stmt_example124_all :=
  lemma62_critical_all 4 ex124V ex124W (4 : Fin 12) (10 : Fin 12) example124_adj example124_int example124_D
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end SGCrit.Fan
