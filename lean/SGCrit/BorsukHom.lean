import SGCrit.Gale

/-!
# Homomorphisms from Borsuk graphs ([ST20, Proposition 19], which contains Proposition 17)

* `uniform_gale`: by compactness of `S^d`, Gale's lemma holds with a uniform margin `η > 0`.
* `exists_hom`: for a vertex `V₀` of `SG(d+2k, k)`, a homomorphism from the Borsuk graph `B(d, η/2)` to `SG(d+2k, k)`
  with all non-interlacing edges at `V₀` deleted ([ST20, Proposition 19]). A point `x` goes to a vertex whose points
  all have `⟪x, x_i⟫ > η/2`; among these, vertices other than `V₀` that are not non-interlacing neighbours of `V₀`
  are preferred, then vertices other than `V₀`, then `V₀`.
-/

namespace SGCrit

open Metric

variable {d k : ℕ}

/-- The points `x` for which some interlacing edge `VW` has `⟪x, x_i⟫ > η` on `V` and `⟪x, x_j⟫ < -η` on `W`. -/
def goodSet (d k : ℕ) (η : ℝ) : Set (Euc d) :=
  {x | ∃ V W : SGVert (d + 2 * k) k, (SG (d + 2 * k) k).Adj V W ∧ Interlacing V.1 W.1 ∧
    (∀ i ∈ V.1, η < inner ℝ x (galePt d i.val)) ∧ (∀ j ∈ W.1, inner ℝ x (galePt d j.val) < -η)}

theorem isOpen_goodSet (η : ℝ) : IsOpen (goodSet d k η) := by
  have e1 : goodSet d k η = ⋃ V : SGVert (d + 2 * k) k, ⋃ W : SGVert (d + 2 * k) k,
      {x : Euc d | (SG (d + 2 * k) k).Adj V W ∧ Interlacing V.1 W.1 ∧
        (∀ i ∈ V.1, η < inner ℝ x (galePt d i.val)) ∧ (∀ j ∈ W.1, inner ℝ x (galePt d j.val) < -η)} := by
    ext x
    simp only [goodSet, Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [e1]
  refine isOpen_iUnion fun V => isOpen_iUnion fun W => ?_
  by_cases hVW : (SG (d + 2 * k) k).Adj V W ∧ Interlacing V.1 W.1
  · have e2 : {x : Euc d | (SG (d + 2 * k) k).Adj V W ∧ Interlacing V.1 W.1 ∧
        (∀ i ∈ V.1, η < inner ℝ x (galePt d i.val)) ∧ (∀ j ∈ W.1, inner ℝ x (galePt d j.val) < -η)} =
        (⋂ i ∈ V.1, {x : Euc d | η < inner ℝ x (galePt d i.val)}) ∩
          (⋂ j ∈ W.1, {x : Euc d | inner ℝ x (galePt d j.val) < -η}) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => ⟨h.2.2.1, h.2.2.2⟩, fun h => ⟨hVW.1, hVW.2, h.1, h.2⟩⟩
    rw [e2]
    apply IsOpen.inter
    · exact isOpen_biInter_finset fun i _ =>
        isOpen_lt continuous_const (continuous_id.inner continuous_const)
    · exact isOpen_biInter_finset fun j _ =>
        isOpen_lt (continuous_id.inner continuous_const) continuous_const
  · have e2 : {x : Euc d | (SG (d + 2 * k) k).Adj V W ∧ Interlacing V.1 W.1 ∧
        (∀ i ∈ V.1, η < inner ℝ x (galePt d i.val)) ∧ (∀ j ∈ W.1, inner ℝ x (galePt d j.val) < -η)} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hVW ⟨h.1, h.2.1⟩
    rw [e2]
    exact isOpen_empty

/-- Gale's lemma with a uniform margin, by compactness of the sphere. -/
theorem uniform_gale (hk : 1 ≤ k) : ∃ η : ℝ, 0 < η ∧ ∀ x ∈ sphere (0 : Euc d) 1, x ∈ goodSet d k η := by
  classical
  have hcover : sphere (0 : Euc d) 1 ⊆ ⋃ m : ℕ, goodSet d k (1 / ((m : ℝ) + 1)) := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_mem_sphere hx one_ne_zero
    obtain ⟨V, W, hadj, hint, hV, hW⟩ := gale d k hk x hx0
    let f : Fin (d + 2 * k) → ℝ := fun i =>
      if i ∈ V.1 then inner ℝ x (galePt d i.val) else if i ∈ W.1 then -inner ℝ x (galePt d i.val) else 1
    have hf : ∀ i, 0 < f i := by
      intro i
      simp only [f]
      split_ifs with h1 h2
      · exact hV i h1
      · exact neg_pos.2 (hW i h2)
      · exact one_pos
    obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ f ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (hf i0)
    refine Set.mem_iUnion.2 ⟨m, V, W, hadj, hint, fun i hi => ?_, fun j hj => ?_⟩
    · have h1 := hi0 i (Finset.mem_univ _)
      have h2 : f i = inner ℝ x (galePt d i.val) := by
        simp only [f]
        rw [ite_eq_left hi]
      linarith
    · have h1 := hi0 j (Finset.mem_univ _)
      have hjV : j ∉ V.1 := fun h => Finset.disjoint_left.1 hadj.2 h hj
      have h2 : f j = -inner ℝ x (galePt d j.val) := by
        simp only [f]
        rw [ite_eq_right hjV, ite_eq_left hj]
      linarith
  have hmono : Monotone fun m : ℕ => goodSet d k (1 / ((m : ℝ) + 1)) := by
    intro m m' hmm' x hx
    obtain ⟨V, W, hadj, hint, hV, hW⟩ := hx
    have hc : (m : ℝ) ≤ m' := Nat.cast_le.2 hmm'
    have hle : 1 / ((m' : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact ⟨V, W, hadj, hint, fun i hi => lt_of_le_of_lt hle (hV i hi), fun j hj => by linarith [hW j hj]⟩
  obtain ⟨m, hm⟩ := (isCompact_sphere (0 : Euc d) 1).elim_directed_cover _
    (fun m => isOpen_goodSet _) hcover hmono.directed_le
  exact ⟨1 / ((m : ℝ) + 1), by positivity, fun x hx => hm hx⟩

/-- [ST20, Proposition 19]: for every vertex `V₀` of `SG(d+2k, k)` some Borsuk graph `B(d, ε)` maps
homomorphically to `SG(d+2k, k)` with all non-interlacing edges at `V₀` deleted. -/
theorem exists_hom (hk : 1 ≤ k) (V₀ : SGVert (d + 2 * k) k) :
    ∃ ε : ℝ, 0 < ε ∧ Nonempty (borsukGraph d ε →g SGminus (d + 2 * k) k V₀) := by
  classical
  obtain ⟨η, hη, hgood⟩ := uniform_gale (d := d) (k := k) hk
  -- the vertices available at `x`, and the non-interlacing neighbours of `V₀`
  let Av : Euc d → SGVert (d + 2 * k) k → Prop := fun x V => ∀ i ∈ V.1, η / 2 < inner ℝ x (galePt d i.val)
  let NI : SGVert (d + 2 * k) k → Prop := fun V => (SG (d + 2 * k) k).Adj V₀ V ∧ ¬ Interlacing V₀.1 V.1
  let φ : Euc d → SGVert (d + 2 * k) k := fun x =>
    if h1 : ∃ V, Av x V ∧ V ≠ V₀ ∧ ¬ NI V then h1.choose
    else if h2 : ∃ V, Av x V ∧ V ≠ V₀ then h2.choose else V₀
  have hav : ∀ x ∈ sphere (0 : Euc d) 1, Av x (φ x) := by
    intro x hx
    obtain ⟨V, W, hadj, hint, hV, hW⟩ := hgood x hx
    have hVav : Av x V := fun i hi => by linarith [hV i hi]
    simp only [φ]
    split_ifs with h1 h2
    · exact h1.choose_spec.1
    · exact h2.choose_spec.1
    · have hV0 : V = V₀ := by
        by_contra hne
        exact h2 ⟨V, hVav, hne⟩
      rw [← hV0]
      exact hVav
  have hφV₀ : ∀ x, φ x = V₀ → ¬ ∃ V, Av x V ∧ V ≠ V₀ := by
    intro x hx h2
    by_cases h1 : ∃ V, Av x V ∧ V ≠ V₀ ∧ ¬ NI V
    · have e : φ x = h1.choose := by
        show (if h1 : ∃ V, Av x V ∧ V ≠ V₀ ∧ ¬ NI V then h1.choose
          else if h2 : ∃ V, Av x V ∧ V ≠ V₀ then h2.choose else V₀) = h1.choose
        rw [dite_eq_left h1]
      rw [e] at hx
      exact h1.choose_spec.2.1 hx
    · have e : φ x = h2.choose := by
        show (if h1 : ∃ V, Av x V ∧ V ≠ V₀ ∧ ¬ NI V then h1.choose
          else if h2 : ∃ V, Av x V ∧ V ≠ V₀ then h2.choose else V₀) = h2.choose
        rw [dite_eq_right h1, dite_eq_left h2]
      rw [e] at hx
      exact h2.choose_spec.2 hx
  have hφNI : ∀ x, (∃ V, Av x V ∧ V ≠ V₀ ∧ ¬ NI V) → φ x ≠ V₀ ∧ ¬ NI (φ x) := by
    intro x h1
    have e : φ x = h1.choose := by
      simp only [φ]
      rw [dite_eq_left h1]
    rw [e]
    exact h1.choose_spec.2
  -- the margin of the inner product with a sum of two nearly antipodal points
  have hsum : ∀ (x y : Euc d) (i : ℕ), |inner ℝ (x + y) (galePt d i)| ≤ ‖x + y‖ := by
    intro x y i
    have h := abs_real_inner_le_norm (x + y) (galePt d i)
    rwa [norm_galePt, mul_one] at h
  have key : ∀ x y : sphere (0 : Euc d) 1, ‖(x : Euc d) + (y : Euc d)‖ < η / 2 → φ x = V₀ →
      φ y ≠ V₀ ∧ ¬ NI (φ y) := by
    intro x y hxy hφ
    obtain ⟨V, W, hadj, hint, hV, hW⟩ := hgood x x.2
    have hVav : Av x V := fun i hi => by linarith [hV i hi]
    have hV0 : V = V₀ := by
      by_contra hne
      exact hφV₀ x hφ ⟨V, hVav, hne⟩
    have hWav : Av y W := by
      intro j hj
      have h1 := hW j hj
      have h3 := neg_le_of_abs_le (hsum x y j.val)
      rw [inner_add_left] at h3
      linarith
    have hWne : W ≠ V₀ := by
      rw [← hV0]
      exact fun h => hadj.1 h.symm
    have hWNI : ¬ NI W := by
      rintro ⟨-, hni⟩
      rw [← hV0] at hni
      exact hni hint
    exact hφNI y ⟨W, hWav, hWne, hWNI⟩
  refine ⟨η / 2, by positivity, ⟨⟨fun x => φ x, ?_⟩⟩⟩
  intro x y hxy
  obtain ⟨-, hlt⟩ := hxy
  have hdisj : Disjoint (φ x).1 (φ y).1 := by
    rw [Finset.disjoint_left]
    intro i hix hiy
    have h1 := hav x x.2 i hix
    have h2 := hav y y.2 i hiy
    have h3 := le_of_abs_le (hsum x y i.val)
    rw [inner_add_left] at h3
    linarith
  have hneq : φ x ≠ φ y := by
    intro he
    have hne' : ((φ x).1).Nonempty := by
      rw [← Finset.card_pos, (φ x).2.1]
      omega
    obtain ⟨i, hi⟩ := hne'
    exact Finset.disjoint_left.1 hdisj hi (he ▸ hi)
  have hlt' : ‖(y : Euc d) + (x : Euc d)‖ < η / 2 :=
    lt_of_eq_of_lt (congrArg (fun v : Euc d => ‖v‖) (add_comm (y : Euc d) (x : Euc d))) hlt
  show (SGminus (d + 2 * k) k V₀).Adj (φ x) (φ y)
  rw [SGminus, SimpleGraph.deleteEdges_adj]
  refine ⟨⟨hneq, hdisj⟩, ?_⟩
  rintro ⟨W, hW, hni⟩
  rcases Sym2.eq_iff.1 hW with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hk' := key x y hlt h1
    apply hk'.2
    refine ⟨?_, ?_⟩
    · rw [← h1]
      exact ⟨hneq, hdisj⟩
    · rw [h2]
      exact hni
  · have hk' := key y x hlt' h2
    apply hk'.2
    refine ⟨?_, ?_⟩
    · rw [← h2]
      exact ⟨hneq.symm, hdisj.symm⟩
    · rw [h1]
      exact hni

end SGCrit
