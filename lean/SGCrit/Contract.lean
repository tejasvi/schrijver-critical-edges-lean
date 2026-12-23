import SGCrit.SpecC
import SGCrit.FromBU

/-!
# The contraction lemma (Lemma 7.1 of the note, version 4)

`lemmaC : stmt_lemmaC`, `lemmaC_critical : stmt_lemmaC_critical` and `lemmaC_BU : stmt_lemmaC_BU`.

The map `φ` deletes one element of each vertex `A` (`delC`): `x` if `x ∈ A`; else `x + 1` if `x + 1 ∈ A`; else
`x + 2` if `x + 2 ∈ A`; else the least element (by label) of `A ∩ W` if there is one, and otherwise the least element
of `A`. In the last two cases rule (iv) of the note deletes instead the first element of `A ∩ W'` after `x + 2` in
cyclic order, or a fixed but arbitrary element of `A` if `A ∩ W'` is empty; the proof uses only that an element of
`W` is deleted when `A` avoids
`x, x + 1, x + 2` and meets `W` (then `A ∩ W = A ∩ W'`), and the statement only claims that some such map `φ`
exists.
The rest is read in `C_{n-2}` through the relabelling `relab x`.
-/

namespace SGCrit

variable {n k : ℕ}

/-! ### Arithmetic of the relabelling -/

theorem mod_cases (s m : ℕ) (hs : s < 2 * m) : s % m = if s < m then s else s - m := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (not_lt.1 h), Nat.mod_eq_of_lt (by omega)]

theorem cycSucc_val' (y : Fin n) : (cycSucc y).val = if y.val + 1 < n then y.val + 1 else 0 := by
  show (y.val + 1) % n = _
  have := y.isLt
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show y.val + 1 = n by omega, Nat.mod_self]

theorem relab_val' (x : Fin n) (i : Fin (n - 2)) :
    (relab x i).val = if i.val + x.val + 2 < n then i.val + x.val + 2 else i.val + x.val + 2 - n := by
  show (i.val + x.val + 2) % n = _
  have := i.isLt
  have := x.isLt
  exact mod_cases _ _ (by omega)

theorem relab_ne_x (x : Fin n) (i : Fin (n - 2)) : relab x i ≠ x := by
  intro h
  have h' := congrArg Fin.val h
  rw [relab_val'] at h'
  have := i.isLt
  have := x.isLt
  split_ifs at h' <;> omega

theorem relab_ne_x1 (x : Fin n) (i : Fin (n - 2)) : relab x i ≠ cycSucc x := by
  intro h
  have h' := congrArg Fin.val h
  rw [relab_val', cycSucc_val'] at h'
  have := i.isLt
  have := x.isLt
  split_ifs at h' <;> omega

theorem relab_injective (x : Fin n) : Function.Injective (relab x) := by
  intro i j h
  have h' := congrArg Fin.val h
  rw [relab_val', relab_val'] at h'
  have := i.isLt
  have := j.isLt
  have := x.isLt
  apply Fin.ext
  split_ifs at h' <;> omega

theorem relab_mk_val (x : Fin n) (m : ℕ) (hm : m < n - 2) :
    (relab x ⟨m, hm⟩).val = if m + x.val + 2 < n then m + x.val + 2 else m + x.val + 2 - n :=
  relab_val' x ⟨m, hm⟩

theorem relab_surj (x y : Fin n) (h1 : y ≠ x) (h2 : y ≠ cycSucc x) : ∃ i, relab x i = y := by
  have hy := y.isLt
  have hx := x.isLt
  have h1' : y.val ≠ x.val := fun e => h1 (Fin.ext e)
  have h2' : y.val ≠ (cycSucc x).val := fun e => h2 (Fin.ext e)
  rw [cycSucc_val'] at h2'
  by_cases hc : x.val + 2 ≤ y.val
  · have hm : y.val - x.val - 2 < n - 2 := by omega
    refine ⟨⟨y.val - x.val - 2, hm⟩, Fin.ext ?_⟩
    rw [relab_mk_val]
    split_ifs <;> omega
  · have hm : y.val + n - x.val - 2 < n - 2 := by split_ifs at h2' <;> omega
    refine ⟨⟨y.val + n - x.val - 2, hm⟩, Fin.ext ?_⟩
    rw [relab_mk_val]
    split_ifs at h2' ⊢ <;> omega

theorem relab_cycSucc (x : Fin n) (i : Fin (n - 2)) (hi : i.val + 1 < n - 2) :
    relab x (cycSucc i) = cycSucc (relab x i) := by
  apply Fin.ext
  have h1 := relab_val' x (cycSucc i)
  have h2 := cycSucc_val' i
  have h3 := cycSucc_val' (relab x i)
  have h4 := relab_val' x i
  have := i.isLt
  have := x.isLt
  rw [h1, h3, h2, h4]
  split_ifs <;> omega

theorem relab_cycSucc_last (x : Fin n) (i : Fin (n - 2)) (hi : i.val + 1 = n - 2) :
    relab x (cycSucc i) = cycSucc (cycSucc x) := by
  apply Fin.ext
  have h1 := relab_val' x (cycSucc i)
  have h2 := cycSucc_val' i
  have h3 := cycSucc_val' (cycSucc x)
  have h4 := cycSucc_val' x
  have := i.isLt
  have := x.isLt
  rw [h1, h3, h2, h4]
  split_ifs <;> omega

theorem cycSucc_relab_last (x : Fin n) (i : Fin (n - 2)) (hi : i.val + 1 = n - 2) :
    cycSucc (relab x i) = x := by
  apply Fin.ext
  have h3 := cycSucc_val' (relab x i)
  have h4 := relab_val' x i
  have := i.isLt
  have := x.isLt
  rw [h3, h4]
  split_ifs <;> omega

/-! ### Sets read in `C_{n-2}` -/

theorem mem_pre {x : Fin n} {S : Finset (Fin n)} {i : Fin (n - 2)} : i ∈ pre x S ↔ relab x i ∈ S := by
  simp [pre]

theorem pre_disjoint {x : Fin n} {S T : Finset (Fin n)} (h : Disjoint S T) : Disjoint (pre x S) (pre x T) := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  rw [mem_pre] at hi hi'
  exact Finset.disjoint_left.mp h hi hi'

theorem pre_eq_of_avoid {x : Fin n} {S T : Finset (Fin n)} (hS : x ∉ S ∧ cycSucc x ∉ S)
    (hT : x ∉ T ∧ cycSucc x ∉ T) (h : pre x S = pre x T) : S = T := by
  ext y
  by_cases h1 : y = x
  · rw [h1]
    exact ⟨fun h' => absurd h' hS.1, fun h' => absurd h' hT.1⟩
  by_cases h2 : y = cycSucc x
  · rw [h2]
    exact ⟨fun h' => absurd h' hS.2, fun h' => absurd h' hT.2⟩
  obtain ⟨i, rfl⟩ := relab_surj x y h1 h2
  rw [← mem_pre, ← mem_pre, h]

theorem pre_erase_of {x : Fin n} {S : Finset (Fin n)} (y : Fin n) (hy : y = x ∨ y = cycSucc x) :
    pre x (S.erase y) = pre x S := by
  ext i
  rw [mem_pre, mem_pre, Finset.mem_erase]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rcases hy with rfl | rfl
    · exact relab_ne_x _ i
    · exact relab_ne_x1 _ i

theorem card_pre {x : Fin n} {S : Finset (Fin n)} (hS : x ∉ S ∧ cycSucc x ∉ S) : (pre x S).card = S.card := by
  have himg : (pre x S).image (relab x) = S := by
    ext y
    rw [Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact mem_pre.mp hi
    · intro hy
      have h1 : y ≠ x := fun e => hS.1 (e ▸ hy)
      have h2 : y ≠ cycSucc x := fun e => hS.2 (e ▸ hy)
      obtain ⟨i, rfl⟩ := relab_surj x y h1 h2
      exact ⟨i, mem_pre.mpr hy, rfl⟩
  have h := Finset.card_image_of_injective (pre x S) (relab_injective x)
  rw [himg] at h
  exact h.symm

theorem pre_cycIndep {x : Fin n} {S : Finset (Fin n)} (hS : CycIndep S)
    (hwrap : ∀ y ∈ S, cycSucc y = x → cycSucc (cycSucc x) ∉ S) : CycIndep (pre x S) := by
  intro i hi hsi
  rw [mem_pre] at hi hsi
  by_cases hl : i.val + 1 < n - 2
  · rw [relab_cycSucc x i hl] at hsi
    exact hS _ hi hsi
  · have hl' : i.val + 1 = n - 2 := by
      have := i.isLt
      omega
    rw [relab_cycSucc_last x i hl'] at hsi
    exact hwrap _ hi (cycSucc_relab_last x i hl') hsi

/-! ### The deleted element and the map `φ` -/

open Classical in
/-- The element deleted from `A` by `φ`. -/
noncomputable def delC (x : Fin n) (W : Finset (Fin n)) (A : SGVert n k) : Fin n :=
  if x ∈ A.1 then x
  else if cycSucc x ∈ A.1 then cycSucc x
  else if cycSucc (cycSucc x) ∈ A.1 then cycSucc (cycSucc x)
  else if h : (A.1.filter (· ∈ W)).Nonempty then (A.1.filter (· ∈ W)).min' h
  else if h' : A.1.Nonempty then A.1.min' h' else x

theorem delC_x {x : Fin n} {W : Finset (Fin n)} {A : SGVert n k} (h : x ∈ A.1) : delC x W A = x := by
  unfold delC
  rw [ite_eq_left h]

theorem delC_x1 {x : Fin n} {W : Finset (Fin n)} {A : SGVert n k} (h0 : x ∉ A.1) (h1 : cycSucc x ∈ A.1) :
    delC x W A = cycSucc x := by
  unfold delC
  rw [ite_eq_right h0, ite_eq_left h1]

theorem delC_x2 {x : Fin n} {W : Finset (Fin n)} {A : SGVert n k} (h0 : x ∉ A.1) (h1 : cycSucc x ∉ A.1)
    (h2 : cycSucc (cycSucc x) ∈ A.1) : delC x W A = cycSucc (cycSucc x) := by
  unfold delC
  rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]

theorem delC_W {x : Fin n} {W : Finset (Fin n)} {A : SGVert n k} (h0 : x ∉ A.1) (h1 : cycSucc x ∉ A.1)
    (h2 : cycSucc (cycSucc x) ∉ A.1) (hW : (A.1.filter (· ∈ W)).Nonempty) : delC x W A ∈ W := by
  classical
  have e : delC x W A = (A.1.filter (· ∈ W)).min' hW := by
    unfold delC
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, dite_eq_left hW]
  rw [e]
  exact (Finset.mem_filter.mp ((A.1.filter (· ∈ W)).min'_mem hW)).2

theorem delC_mem {x : Fin n} {W : Finset (Fin n)} {A : SGVert n k} (hk : 1 ≤ k) : delC x W A ∈ A.1 := by
  classical
  have hne : A.1.Nonempty := by
    rw [← Finset.card_pos, A.2.1]
    omega
  unfold delC
  split_ifs with h0 h1 h2 h3
  · exact h0
  · exact h1
  · exact h2
  · exact (Finset.mem_filter.mp ((A.1.filter (· ∈ W)).min'_mem h3)).1
  · exact A.1.min'_mem _

theorem erase_avoid {x : Fin n} {W : Finset (Fin n)} (A : SGVert n k) :
    x ∉ A.1.erase (delC x W A) ∧ cycSucc x ∉ A.1.erase (delC x W A) := by
  by_cases h0 : x ∈ A.1
  · rw [delC_x h0]
    exact ⟨Finset.notMem_erase x A.1, fun h => A.2.2 x h0 (Finset.mem_of_mem_erase h)⟩
  · by_cases h1 : cycSucc x ∈ A.1
    · rw [delC_x1 h0 h1]
      exact ⟨fun h => h0 (Finset.mem_of_mem_erase h), Finset.notMem_erase _ A.1⟩
    · exact ⟨fun h => h0 (Finset.mem_of_mem_erase h), fun h => h1 (Finset.mem_of_mem_erase h)⟩

theorem erase_wrap {x : Fin n} {W : Finset (Fin n)} (A : SGVert n k) :
    ∀ y ∈ A.1.erase (delC x W A), cycSucc y = x → cycSucc (cycSucc x) ∉ A.1.erase (delC x W A) := by
  intro y hy hyx hx2
  by_cases h0 : x ∈ A.1
  · exact A.2.2 y (Finset.mem_of_mem_erase hy) (hyx ▸ h0)
  · by_cases h1 : cycSucc x ∈ A.1
    · exact A.2.2 _ h1 (Finset.mem_of_mem_erase hx2)
    · by_cases h2 : cycSucc (cycSucc x) ∈ A.1
      · rw [delC_x2 h0 h1 h2] at hx2
        exact Finset.notMem_erase _ A.1 hx2
      · exact h2 (Finset.mem_of_mem_erase hx2)

/-- The vertex `φ(A)` of `SG(n-2,k-1)`. -/
noncomputable def phiC (hk : 1 ≤ k) (x : Fin n) (W : Finset (Fin n)) (A : SGVert n k) : SGVert (n - 2) (k - 1) :=
  ⟨pre x (A.1.erase (delC x W A)),
    by rw [card_pre (erase_avoid A), Finset.card_erase_of_mem (delC_mem hk), A.2.1],
    pre_cycIndep (fun y hy hs => A.2.2 y (Finset.mem_of_mem_erase hy) (Finset.mem_of_mem_erase hs)) (erase_wrap A)⟩

theorem phiC_val (hk : 1 ≤ k) (x : Fin n) (W : Finset (Fin n)) (A : SGVert n k) :
    (phiC hk x W A).1 = pre x (A.1.erase (delC x W A)) := rfl

/-- `φ` is a homomorphism `SG(n,k) → SG(n-2,k-1)` (for `k ≥ 2`). -/
noncomputable def phiHom (hk : 2 ≤ k) (x : Fin n) (W : Finset (Fin n)) : SG n k →g SG (n - 2) (k - 1) where
  toFun := phiC (by omega) x W
  map_rel' := by
    intro A B hAB
    obtain ⟨-, hd⟩ := hAB
    have hd' : Disjoint (phiC (by omega) x W A).1 (phiC (by omega) x W B).1 := by
      rw [phiC_val, phiC_val]
      apply pre_disjoint
      exact Finset.disjoint_of_subset_left (Finset.erase_subset _ _)
        (Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hd)
    refine ⟨fun he => ?_, hd'⟩
    have hne : (phiC (by omega) x W A).1.Nonempty := by
      rw [← Finset.card_pos, (phiC (by omega) x W A).2.1]
      omega
    obtain ⟨i, hi⟩ := hne
    rw [he] at hd'
    exact Finset.disjoint_left.mp hd' (he ▸ hi) (he ▸ hi)

/-! ### The contraction lemma -/

/-- The contraction lemma (Lemma 7.1), with no named input. -/
theorem lemmaC : stmt_lemmaC := by
  intro n k V W x hk hn hadj hxV hx1W hx2V
  have hk1 : 1 ≤ k := by omega
  have hd := hadj.2
  have hxW : x ∉ W.1 := fun h => Finset.disjoint_left.mp hd hxV h
  have hx1V : cycSucc x ∉ V.1 := fun h => Finset.disjoint_left.mp hd h hx1W
  let φ := phiHom hk x W.1
  have hφ : ∀ A, (φ A).1 = pre x (A.1.erase (delC x W.1 A)) := fun A => rfl
  have hφV : (φ V).1 = pre x V.1 := by
    rw [hφ, delC_x hxV, pre_erase_of x (Or.inl rfl)]
  have hφW : (φ W).1 = pre x W.1 := by
    rw [hφ, delC_x1 hxW hx1W, pre_erase_of _ (Or.inr rfl)]
  -- the erased sets of `V` and `W`
  have hVe : x ∉ V.1.erase x ∧ cycSucc x ∉ V.1.erase x :=
    ⟨Finset.notMem_erase x V.1, fun h => hx1V (Finset.mem_of_mem_erase h)⟩
  have hWe : x ∉ W.1.erase (cycSucc x) ∧ cycSucc x ∉ W.1.erase (cycSucc x) :=
    ⟨fun h => hxW (Finset.mem_of_mem_erase h), Finset.notMem_erase _ W.1⟩
  have hx2x : cycSucc (cycSucc x) ≠ x := by
    intro e
    have h' := congrArg Fin.val e
    rw [cycSucc_val', cycSucc_val'] at h'
    have := x.isLt
    split_ifs at h' <;> omega
  -- if `φ(A) = V'` then `A = V`
  have keyV : ∀ A : SGVert n k, (φ A).1 = pre x V.1 → A = V := by
    intro A hA
    rw [hφ, ← pre_erase_of (S := V.1) x (Or.inl rfl)] at hA
    have heq := pre_eq_of_avoid (erase_avoid A) hVe hA
    have hx2 : cycSucc (cycSucc x) ∈ V.1.erase x := Finset.mem_erase.mpr ⟨hx2x, hx2V⟩
    by_cases h0 : x ∈ A.1
    · rw [delC_x h0] at heq
      apply Subtype.ext
      rw [← Finset.insert_erase h0, ← Finset.insert_erase hxV, heq]
    · exfalso
      by_cases h1 : cycSucc x ∈ A.1
      · rw [← heq] at hx2
        exact A.2.2 _ h1 (Finset.mem_of_mem_erase hx2)
      · rw [← heq] at hx2
        have h2 : cycSucc (cycSucc x) ∈ A.1 := Finset.mem_of_mem_erase hx2
        rw [delC_x2 h0 h1 h2] at hx2
        exact Finset.notMem_erase _ A.1 hx2
  -- if `φ(B) = W'` and `B` is disjoint from `V` then `B = W`
  have keyW : ∀ B : SGVert n k, Disjoint V.1 B.1 → (φ B).1 = pre x W.1 → B = W := by
    intro B hVB hB
    rw [hφ, ← pre_erase_of (S := W.1) (cycSucc x) (Or.inr rfl)] at hB
    have heq := pre_eq_of_avoid (erase_avoid B) hWe hB
    have h0 : x ∉ B.1 := fun h => Finset.disjoint_left.mp hVB hxV h
    have h2 : cycSucc (cycSucc x) ∉ B.1 := fun h => Finset.disjoint_left.mp hVB hx2V h
    by_cases h1 : cycSucc x ∈ B.1
    · rw [delC_x1 h0 h1] at heq
      apply Subtype.ext
      rw [← Finset.insert_erase h1, ← Finset.insert_erase hx1W, heq]
    · exfalso
      have hWne : (W.1.erase (cycSucc x)).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hx1W, W.2.1]
        omega
      obtain ⟨w, hw⟩ := hWne
      have hwB : w ∈ B.1.erase (delC x W.1 B) := heq ▸ hw
      have hBW : (B.1.filter (· ∈ W.1)).Nonempty :=
        ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hwB, Finset.mem_of_mem_erase hw⟩⟩
      have hdW := delC_W (W := W.1) h0 h1 h2 hBW
      have hdB := delC_mem (x := x) (W := W.1) (A := B) hk1
      have hdne : delC x W.1 B ≠ cycSucc x := fun e => h1 (e ▸ hdB)
      have : delC x W.1 B ∈ W.1.erase (cycSucc x) := Finset.mem_erase.mpr ⟨hdne, hdW⟩
      rw [← heq] at this
      exact Finset.notMem_erase _ B.1 this
  refine ⟨φ V, φ W, φ, hφV, hφW, φ.map_rel hadj, ?_, ?_, ?_⟩
  · intro A i hi
    rw [hφ, mem_pre] at hi
    exact Finset.mem_of_mem_erase hi
  · intro A B hAB he
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hA : A = V := keyV A (by rw [h1, hφV])
      subst hA
      have hB : B = W := keyW B hAB.2 (by rw [h2, hφW])
      rw [hB]
    · have hB : B = V := keyV B (by rw [h2, hφV])
      subst hB
      have hA : A = W := keyW A hAB.2.symm (by rw [h1, hφW])
      rw [hA, Sym2.eq_swap]
  · intro m hcol
    obtain ⟨C⟩ := hcol
    refine ⟨SimpleGraph.Coloring.mk (fun A => C (φ A)) ?_⟩
    intro A B hAB
    rw [SimpleGraph.deleteEdges_adj] at hAB
    obtain ⟨hadjAB, hnot⟩ := hAB
    apply C.valid
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨φ.map_rel hadjAB, fun hmem => hnot ?_⟩
    rw [Set.mem_singleton_iff] at hmem ⊢
    rcases Sym2.eq_iff.mp hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hA : A = V := keyV A (by rw [h1, hφV])
      subst hA
      have hB : B = W := keyW B hadjAB.2 (by rw [h2, hφW])
      rw [hB]
    · have hB : B = V := keyV B (by rw [h2, hφV])
      subst hB
      have hA : A = W := keyW A hadjAB.2.symm (by rw [h1, hφW])
      rw [hA, Sym2.eq_swap]

/-- The contraction lemma, criticality, relative to the named input `premise_LS n k`. -/
theorem lemmaC_critical : stmt_lemmaC_critical := by
  intro n k V W x V' W' hk hn hLS hadj hxV hx1W hx2V hV' hW' hcrit
  obtain ⟨V'', W'', φ, hV'', hW'', -, -, -, htrans⟩ := lemmaC n k V W x hk hn hadj hxV hx1W hx2V
  have e1 : V' = V'' := Subtype.ext (hV'.trans hV''.symm)
  have e2 : W' = W'' := Subtype.ext (hW'.trans hW''.symm)
  subst e1
  subst e2
  unfold IsCriticalEdge at hcrit ⊢
  have h1 : ((SG n k).deleteEdges {s(V, W)}).chromaticNumber ≤
      ((SG (n - 2) (k - 1)).deleteEdges {s(V', W')}).chromaticNumber :=
    SimpleGraph.chromaticNumber_le_of_forall_imp (fun m hm => htrans m hm)
  have h2 : (SG (n - 2) (k - 1)).chromaticNumber ≤ ((n - 2 * k + 2 : ℕ) : ℕ∞) := by
    have hc := sg_colorable (n - 2) (k - 1) (by omega) (by omega)
    have e : n - 2 - 2 * (k - 1) + 2 = n - 2 * k + 2 := by omega
    rw [e] at hc
    exact hc.chromaticNumber_le
  have h3 : ((n - 2 * k + 1 : ℕ) : ℕ∞) < (SG n k).chromaticNumber := by
    apply not_le.mp
    intro h
    exact hLS (SimpleGraph.chromaticNumber_le_iff_colorable.mp h)
  have h4 : ((n - 2 * k + 2 : ℕ) : ℕ∞) ≤ (SG n k).chromaticNumber := by
    have e : ((n - 2 * k + 2 : ℕ) : ℕ∞) = ((n - 2 * k + 1 : ℕ) : ℕ∞) + 1 := by
      push_cast
      ring
    rw [e]
    exact (ENat.add_one_le_iff (ENat.natCast_ne_top _)).mpr h3
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le hcrit (h2.trans h4))

/-- The contraction lemma, criticality, with the Borsuk graph bound as its only named input. -/
theorem lemmaC_BU : stmt_lemmaC_BU := by
  intro hBU n k V W x V' W' hk hn hadj hxV hx1W hx2V hV' hW' hcrit
  exact lemmaC_critical n k V W x V' W' hk hn (schrijver_BU hBU n k (by omega) (by omega)) hadj hxV hx1W hx2V
    hV' hW' hcrit

end SGCrit
