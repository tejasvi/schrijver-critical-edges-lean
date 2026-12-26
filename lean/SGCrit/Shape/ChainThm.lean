import SGCrit.SpecN
import SGCrit.Shape.ChainCol
import SGCrit.Shape.LongThm

/-!
# Theorem 4.4 of the note

* `chain_norm`: an interlacing edge of the form `ChainForm` with `t - 1 ∈ V` gives a `CEdge`; its colouring is the one of
  `SGCrit.Shape.ChainCol`.
* `chain_colouring`: the general case, by a rotation, a reflection, and an exchange of the two ends.
* `chain_critical`: with `χ(SG(n,k)) = n - 2k + 2` the edge is critical. -/

namespace SGCrit.Shape

variable {n k : ℕ}

theorem ChainForm.symm {t r : ℕ} {V W : SGVert n k} (h : ChainForm t r V W) : ChainForm t r W V := by
  have hs : ∀ X Y : SGVert n k, SpecialEdge W V X Y → SpecialEdge V W Y X := fun X Y h1 => by
    unfold SpecialEdge at h1 ⊢
    rw [Finset.union_comm V.1 W.1]
    exact ⟨h1.2.1, h1.1, h1.2.2.symm⟩
  have hf : ∀ (X Y : SGVert n k) (q : Fin n), FirstFlip t W V X Y q → FirstFlip t V W Y X q := fun X Y q h1 => by
    refine ⟨fun x hx => (h1.1 x hx).symm, ?_, h1.2.2.1.symm, fun x hx => (h1.2.2.2 x hx).symm⟩
    rw [Finset.union_comm]
    exact h1.2.1
  refine ⟨h.le, ?_, ?_, ?_, h.long, ?_, ?_⟩
  · rw [Finset.union_comm]
    exact h.comp
  · rw [Finset.union_comm]
    exact h.run
  · rw [Finset.union_comm]
    exact h.next
  · intro X Y q h1 h2
    rw [Finset.union_comm]
    exact h.single Y X q (hs X Y h1) (hf X Y q h2)
  · rintro ⟨X, Y, q, h1, h2, h3⟩
    exact h.room ⟨Y, X, q, hs X Y h1, hf X Y q h2, h3⟩

/-- `FlipAt` in terms of the statement file. -/
theorem firstFlip_of_flipAt {t : ℕ} {V W : SGVert n k} (hdis : ∀ x ∈ V.1, x ∉ W.1) {X Y : Finset (Fin n)} {q : Fin n}
    (h : FlipAt V.1 W.1 k t X Y q) : SpecialEdge V W ⟨X, h.cardX, h.indX⟩ ⟨Y, h.cardY, h.indY⟩ ∧
      FirstFlip t V W ⟨X, h.cardX, h.indX⟩ ⟨Y, h.cardY, h.indY⟩ q := by
  have hY : ∀ x, (x ∈ X ↔ x ∈ V.1) → (x ∈ Y ↔ x ∈ W.1) := fun x hx => by
    rw [h.compl, hx]
    constructor
    · rintro ⟨h1, h2⟩
      exact h1.resolve_left h2
    · intro h1
      exact ⟨Or.inr h1, fun h2 => hdis x h2 h1⟩
  refine ⟨⟨fun x hx => Finset.mem_union.mpr (h.subX x hx), fun x hx => Finset.mem_union.mpr ((h.compl x).mp hx).1,
    Finset.disjoint_left.mpr fun x hx hx' => ((h.compl x).mp hx').2 hx⟩,
    fun x hx => ⟨h.agr x hx, hY x (h.agr x hx)⟩, Finset.mem_union.mpr h.mem, ⟨?_, h.at_q⟩,
    fun x hx => ⟨h.before x hx, hY x (h.before x hx)⟩⟩
  show q ∈ Y ↔ q ∈ V.1
  rw [h.compl, h.at_q]
  constructor
  · rintro ⟨h1, h2⟩
    exact h1.resolve_right h2
  · intro h1
    exact ⟨Or.inl h1, hdis q h1⟩

/-- The normal form with `t - 1 ∈ V`. -/
theorem chain_norm {t r : ℕ} (V W : SGVert n k) (hadj : (SG n k).Adj V W) (hil : Interlacing V.1 W.1) (h : ChainForm t r V W)
    (ht : ∀ x : Fin n, x.val + 1 = t → x ∈ V.1) : ((SG n k).deleteEdges {s(V, W)}).Colorable (n - 2 * k + 1) := by
  have hdis : ∀ x ∈ V.1, x ∉ W.1 := fun x hx hx' => Finset.disjoint_left.mp hadj.2 hx hx'
  have hle := h.le
  have hlong := h.long
  have halt := alternate V.2.2 W.2.2 hdis (show t ≤ n by omega) (fun x hx => Finset.mem_union.mp (h.comp x hx)) ht
  refine CEdge.colorable
    { V := V.1
      W := W.1
      t := t
      r := r
      indV := V.2.2
      indW := W.2.2
      cardV := V.2.1
      cardW := W.2.1
      dis := hdis
      long := hlong
      tr := hle
      pV := fun x hx => (halt x hx).1
      pW := fun x hx => (halt x hx).2
      run := fun x h1 h2 h3 => h.run x h1 h2 (Finset.mem_union.mpr h3)
      next := ?_
      alt := ?_
      single := ?_
      room := ?_ } V W rfl rfl
  · intro x hx
    have hxn := x.isLt
    obtain ⟨p, hp⟩ : ∃ p : Fin n, p.val + 1 = t := ⟨⟨t - 1, by omega⟩, by show t - 1 + 1 = t; omega⟩
    refine (hil.alt (h.next x hx) (fun e => ?_) (fun u h1 h2 => ?_)).1 (ht p hp)
    · rw [e] at hp
      omega
    · have hun := u.isLt
      rw [fwd_eq] at h1 h2
      rw [fwd_eq, ite_eq_left (show p.val ≤ x.val by omega)] at h2
      split_ifs at h1 h2
      · exact h.run u (by omega) (by omega)
      · omega
  · intro a c b hac hcb haT hc hbT
    have hbn := b.isLt
    have e1 : cycSucc c = b := Fin.ext (by rw [cycSucc_val_of_lt (by omega)]; exact hcb)
    have e2 : cycPred c = a := by
      apply cycSucc_injective
      rw [cycSucc_cycPred]
      exact (Fin.ext (by rw [cycSucc_val_of_lt (by omega)]; exact hac)).symm
    have h1 := hil.alt_nbr (by omega) (c := c) (fun h2 => hc (Finset.mem_union.mp h2)) (by rw [e1]; exact Finset.mem_union.mpr hbT)
    rw [e1, e2] at h1
    exact ⟨fun h2 => haT.resolve_left (fun h3 => hdis b h2 (h1.1 h3)), h1.2⟩
  · intro X Y q hF
    obtain ⟨h1, h2⟩ := firstFlip_of_flipAt hdis hF
    rcases h.single _ _ q h1 h2 with h3 | ⟨a, ha, haT⟩
    · exact Or.inl h3
    · exact Or.inr ⟨a, ha, Finset.mem_union.mp haT⟩
  · rintro ⟨X, Y, q, hF, hq⟩
    obtain ⟨h1, h2⟩ := firstFlip_of_flipAt hdis hF
    exact h.room ⟨_, _, q, h1, h2, hq⟩

/-- **Theorem 4.4, colouring part.** -/
theorem chain_colouring : stmt_chain_colouring := by
  intro n k V W hadj hil hform
  obtain ⟨t, r, m, h⟩ := hform
  have key : ∀ V W : SGVert n k, (SG n k).Adj V W → Interlacing V.1 W.1 → ChainForm t r V W →
      ((SG n k).deleteEdges {s(V, W)}).Colorable (n - 2 * k + 1) := by
    intro V W hadj hil h
    have hlong := h.long
    have hle := h.le
    obtain ⟨p, hp⟩ : ∃ p : Fin n, p.val + 1 = t := ⟨⟨t - 1, by omega⟩, by show t - 1 + 1 = t; omega⟩
    rcases Finset.mem_union.mp (h.comp p (by omega)) with h1 | h1
    · exact chain_norm V W hadj hil h (fun x hx => by rwa [show x = p from Fin.ext (by omega)])
    · have h2 := chain_norm W V hadj.symm ⟨hil.2, hil.1⟩ h.symm (fun x hx => by rwa [show x = p from Fin.ext (by omega)])
      rwa [Sym2.eq_swap] at h2
  rcases h with h | h
  · exact colorable_of_rot m (key _ _ (rotV_adj m hadj) (hil.rotSet m) h)
  · exact colorable_of_refl (colorable_of_rot m (key _ _ (rotV_adj m (reflV_adj hadj)) ((interlacing_refl hil).rotSet m) h))

/-- **Theorem 4.4 of the note.** An interlacing edge that has the form `ChainForm` after a rotation, or after a reflection and a rotation,
is critical. -/
theorem chain_critical : stmt_chain := fun n k V W hadj hil h => critical_of_colouring hadj (chain_colouring n k V W hadj hil h)

end SGCrit.Shape
