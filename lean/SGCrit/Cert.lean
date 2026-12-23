import SGCrit.Mask

/-!
# Kernel-checked colouring certificates for `SG(n,k) - VW`

The check takes a list `VL` of the masks of all vertices of `SG(n,k)` (`VertsComplete`, defined through Mathlib's
`powersetCard`; it is proved for the generator `cycSets` in `SGCrit.Gen`), the masks of the ends `V`, `W`, a list `D`
of anchor positions and a list `cols` of colours aligned with `VL`. The anchors let most vertices go unchecked:
two vertices of colour `c` that both contain position `D[c]` intersect, so they are not
adjacent. Every other vertex is compared with all vertices. `certOK` is a Boolean function evaluated by the kernel
(`decide +kernel`); `colorable_of_certOK` turns a successful check into a proper colouring of `SG(n,k) - VW` with
`m` colours.
-/

namespace SGCrit

/-- `VL` contains the mask of every vertex of `SG(n,k)`. -/
def VertsComplete (n k : ℕ) (VL : List ℕ) : Prop :=
  ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (∀ i ∈ S, cycSucc i ∉ S) → toMask S ∈ VL

theorem mem_of_vertsComplete {n k : ℕ} {VL : List ℕ} (h : VertsComplete n k VL) (A : SGVert n k) :
    toMask A.1 ∈ VL :=
  h A.1 (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, A.2.1⟩) A.2.2

/-- The colour `p.2` of the vertex with mask `p.1` is anchored: the vertex contains the anchor of its colour. -/
def anchored (D : List ℕ) (p : ℕ × ℕ) : Bool :=
  Nat.blt p.2 D.length && p.1.testBit (D.getD p.2 0)

/-- `{a, b} = {Vm, Wm}`. -/
def isPair (a b Vm Wm : ℕ) : Bool :=
  (Nat.beq a Vm && Nat.beq b Wm) || (Nat.beq a Wm && Nat.beq b Vm)

/-- Two coloured vertices are compatible: they intersect, or they form the deleted edge, or their colours differ. -/
def pairOK (Vm Wm : ℕ) (p q : ℕ × ℕ) : Bool :=
  !(Nat.beq (Nat.land p.1 q.1) 0) || isPair p.1 q.1 Vm Wm || !(Nat.beq p.2 q.2)

/-- The certificate check. -/
def certOK (VL : List ℕ) (Vm Wm : ℕ) (D : List ℕ) (m : ℕ) (cols : List ℕ) : Bool :=
  Nat.beq cols.length VL.length && cols.all (fun c => Nat.blt c m) &&
    (VL.zip cols).all (fun p => anchored D p || (VL.zip cols).all (fun q => pairOK Vm Wm p q))

theorem exists_mem_zip_of_mem {α β : Type} :
    ∀ (l : List α) (l' : List β), l.length = l'.length → ∀ x ∈ l, ∃ c, (x, c) ∈ l.zip l'
  | [], [], _, x, hx => absurd hx List.not_mem_nil
  | a :: l, b :: l', h, x, hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨b, by simp⟩
      · obtain ⟨c, hc⟩ := exists_mem_zip_of_mem l l' (by simpa using h) x hx
        exact ⟨c, by simp [hc]⟩
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h

theorem isPair_of_pairOK {Vm Wm : ℕ} {p q : ℕ × ℕ} (hq : pairOK Vm Wm p q = true)
    (hland : Nat.land p.1 q.1 = 0) (hc : p.2 = q.2) : isPair p.1 q.1 Vm Wm = true := by
  unfold pairOK at hq
  rw [hland, hc] at hq
  simpa using hq

theorem colorable_of_certOK {n k : ℕ} {VL : List ℕ} (hVL : VertsComplete n k VL) (V W : SGVert n k)
    (D : List ℕ) (m : ℕ) (cols : List ℕ) (h : certOK VL (toMask V.1) (toMask W.1) D m cols = true) :
    ((SG n k).deleteEdges {s(V, W)}).Colorable m := by
  simp only [certOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨hlen, hcol⟩, hpair⟩ := h
  have hlen' : VL.length = cols.length := (Nat.eq_of_beq_eq_true hlen).symm
  have hex : ∀ A : SGVert n k, ∃ c, (toMask A.1, c) ∈ VL.zip cols := fun A =>
    exists_mem_zip_of_mem VL cols hlen' _ (mem_of_vertsComplete hVL A)
  let col : SGVert n k → ℕ := fun A => Classical.choose (hex A)
  have hmem : ∀ A, (toMask A.1, col A) ∈ VL.zip cols := fun A => Classical.choose_spec (hex A)
  have hlt : ∀ A, col A < m := fun A => by
    have := hcol _ (List.of_mem_zip (hmem A)).2
    exact Nat.le_of_ble_eq_true this
  refine ⟨SimpleGraph.Coloring.mk (fun A => (⟨col A, hlt A⟩ : Fin m)) ?_⟩
  intro A B hAB heq
  rw [SimpleGraph.deleteEdges_adj] at hAB
  obtain ⟨⟨_, hdisj⟩, hne⟩ := hAB
  have hc : col A = col B := congrArg Fin.val heq
  have hland : Nat.land (toMask A.1) (toMask B.1) = 0 := toMask_land_eq_zero hdisj
  have hland' : Nat.land (toMask B.1) (toMask A.1) = 0 := toMask_land_eq_zero hdisj.symm
  -- the deleted edge
  have pairEdge : ∀ X Y : SGVert n k, isPair (toMask X.1) (toMask Y.1) (toMask V.1) (toMask W.1) = true →
      s(X, Y) = s(V, W) := by
    intro X Y hp
    simp only [isPair, Bool.or_eq_true, Bool.and_eq_true] at hp
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Subtype.ext (toMask_injective (Nat.eq_of_beq_eq_true h1)),
        Subtype.ext (toMask_injective (Nat.eq_of_beq_eq_true h2))]
    · rw [Subtype.ext (toMask_injective (Nat.eq_of_beq_eq_true h1)),
        Subtype.ext (toMask_injective (Nat.eq_of_beq_eq_true h2))]
      exact Sym2.eq_swap
  have hne' : s(A, B) ≠ s(V, W) := fun h => hne (Set.mem_singleton_iff.mpr h)
  rcases hpair _ (hmem A) with hA | hA
  · rcases hpair _ (hmem B) with hB | hB
    · simp only [anchored, Bool.and_eq_true] at hA hB
      rw [hc] at hA
      exact not_disjoint_of_testBit hA.2 hB.2 hdisj
    · have hq := isPair_of_pairOK (hB _ (hmem A)) hland' hc.symm
      exact hne' ((Sym2.eq_swap).trans (pairEdge B A hq))
  · have hq := isPair_of_pairOK (hA _ (hmem B)) hland hc
    exact hne' (pairEdge A B hq)

end SGCrit
