import SGCrit.Contract
import SGCrit.RotEdge

/-!
# The level form of the contraction lemma (Corollary 7.3 of the note, version 4), colouring form

Contracting a component of size at least three (Lemma 7.1, `lemmaC`) keeps the edge interlacing
(`interlacing_pre`). Hence, for fixed `d ≥ 1` and `K ≥ 2`: if `SG(2K+d,K) - VW` has a proper colouring with `d + 1`
colours for every interlacing edge `VW`, and so has `SG(2k+d,k) - VW` for every `k > K` and every interlacing edge
`VW` with no three cyclically consecutive positions in `V ∪ W`, then so has `SG(2k+d,k) - VW` for every `k ≥ K` and
every interlacing edge (`corL`). Such edges exist only for `k ≤ d` (`three_mul_le_of_not_hasThree`).
-/

namespace SGCrit

variable {n : ℕ}

/-! ### Distances around the contracted cycle -/

theorem fwd_relab (x : Fin n) (i j : Fin (n - 2)) :
    fwd (relab x i) (relab x j) = if i.val ≤ j.val then j.val - i.val else j.val + n - i.val := by
  have := i.isLt; have := j.isLt; have := x.isLt
  rw [fwd_eq, relab_val', relab_val']
  split_ifs <;> omega

theorem fwd_relab_x (x : Fin n) (i : Fin (n - 2)) : fwd (relab x i) x = n - 2 - i.val := by
  have := i.isLt; have := x.isLt
  rw [fwd_eq, relab_val']
  split_ifs <;> omega

theorem fwd_relab_x1 (x : Fin n) (i : Fin (n - 2)) : fwd (relab x i) (cycSucc x) = n - 1 - i.val := by
  have := i.isLt; have := x.isLt
  rw [fwd_eq, relab_val', cycSucc_val']
  split_ifs <;> omega

theorem relab_zero (x : Fin n) (h : 0 < n - 2) : relab x ⟨0, h⟩ = cycSucc (cycSucc x) := by
  apply Fin.ext
  have := x.isLt
  rw [relab_val', cycSucc_val', cycSucc_val']
  simp only
  split_ifs <;> omega

theorem fwd_small (i j : Fin (n - 2)) :
    fwd i j = if i.val ≤ j.val then j.val - i.val else j.val + (n - 2) - i.val := fwd_eq i j

/-! ### Contraction keeps interlacing -/

theorem interlacing_pre {x : Fin n} {V W : Finset (Fin n)} (hVW : Disjoint V W) (hil : Interlacing V W)
    (hx : x ∈ V) (hx1 : cycSucc x ∈ W) (hx2 : cycSucc (cycSucc x) ∈ V) (hn : 3 ≤ n) :
    Interlacing (pre x V) (pre x W) := by
  have h0 : 0 < n - 2 := by omega
  have h0v : ((⟨0, h0⟩ : Fin (n - 2)) : ℕ) = 0 := rfl
  have hz : relab x ⟨0, h0⟩ = cycSucc (cycSucc x) := relab_zero x h0
  have notW : ∀ y ∈ W, y ≠ x := fun y hy e => Finset.disjoint_left.mp hVW hx (e ▸ hy)
  have notV1 : ∀ v ∈ V, v ≠ cycSucc x := fun v hv e => Finset.disjoint_left.mp hVW hv (e ▸ hx1)
  constructor
  · intro i hi i' hi' hne
    rw [mem_pre] at hi hi'
    have hii : relab x i ≠ relab x i' := fun e => hne (relab_injective x e)
    obtain ⟨y, hyW, hy1, hy2⟩ := hil.1 _ hi _ hi' hii
    have := i.isLt; have := i'.isLt
    have hne' : i.val ≠ i'.val := fun e => hne (Fin.ext e)
    by_cases hyx1 : y = cycSucc x
    · subst hyx1
      rw [fwd_relab_x1, fwd_relab] at hy2
      have hlt : i'.val < i.val := by split_ifs at hy2 <;> omega
      by_cases hi0 : i'.val = 0
      · -- use the element `x` of `V`
        obtain ⟨y', hy'W, hy'1, hy'2⟩ := hil.1 _ hi x hx (relab_ne_x x i)
        rw [fwd_relab_x] at hy'2
        have hy'x1 : y' ≠ cycSucc x := by
          intro e; rw [e, fwd_relab_x1] at hy'2; omega
        obtain ⟨j, rfl⟩ := relab_surj x y' (notW y' hy'W) hy'x1
        refine ⟨j, mem_pre.mpr hy'W, ?_⟩
        rw [fwd_relab] at hy'1 hy'2
        have := j.isLt
        rw [fwd_small, fwd_small]
        split_ifs at hy'1 hy'2 ⊢ <;> omega
      · -- use the element `x + 2` of `V`
        have hne0 : relab x ⟨0, h0⟩ ≠ relab x i' := fun e => hi0 (congrArg Fin.val (relab_injective x e)).symm
        obtain ⟨y'', hy''W, hy''1, hy''2⟩ := hil.1 _ (hz ▸ hx2) _ hi' hne0
        rw [fwd_relab] at hy''2
        have hy''x1 : y'' ≠ cycSucc x := by
          intro e; rw [e, fwd_relab_x1] at hy''2; split_ifs at hy''2 <;> omega
        obtain ⟨j, rfl⟩ := relab_surj x y'' (notW y'' hy''W) hy''x1
        refine ⟨j, mem_pre.mpr hy''W, ?_⟩
        rw [fwd_relab] at hy''1 hy''2
        have := j.isLt
        rw [fwd_small, fwd_small]
        simp only at hy''1 hy''2
        split_ifs at hy''1 hy''2 ⊢ <;> omega
    · obtain ⟨j, rfl⟩ := relab_surj x y (notW y hyW) hyx1
      refine ⟨j, mem_pre.mpr hyW, ?_⟩
      rw [fwd_relab] at hy1 hy2
      rw [fwd_relab] at hy2
      have := j.isLt
      rw [fwd_small, fwd_small]
      split_ifs at hy1 hy2 ⊢ <;> omega
  · intro j hj j' hj' hne
    rw [mem_pre] at hj hj'
    have hjj : relab x j ≠ relab x j' := fun e => hne (relab_injective x e)
    obtain ⟨v, hvV, hv1, hv2⟩ := hil.2 _ hj _ hj' hjj
    have := j.isLt; have := j'.isLt
    have hne' : j.val ≠ j'.val := fun e => hne (Fin.ext e)
    by_cases hvx : v = x
    · subst v
      rw [fwd_relab_x, fwd_relab] at hv2
      have hlt : j'.val < j.val := by split_ifs at hv2 <;> omega
      have hj'0 : j'.val ≠ 0 := by
        intro e
        have : relab x j' = relab x ⟨0, h0⟩ := congrArg (relab x) (Fin.ext e)
        rw [this, hz] at hj'
        exact Finset.disjoint_left.mp hVW hx2 hj'
      refine ⟨⟨0, h0⟩, mem_pre.mpr (hz ▸ hx2), ?_⟩
      rw [fwd_small, fwd_small]
      simp only
      split_ifs <;> omega
    · obtain ⟨i, rfl⟩ := relab_surj x v hvx (notV1 v hvV)
      refine ⟨i, mem_pre.mpr hvV, ?_⟩
      rw [fwd_relab] at hv1 hv2
      rw [fwd_relab] at hv2
      have := i.isLt
      rw [fwd_small, fwd_small]
      split_ifs at hv1 hv2 ⊢ <;> omega

/-! ### Three consecutive positions alternate -/

theorem three_cases {V W : Finset (Fin n)} (hV : CycIndep V) (hW : CycIndep W) {x : Fin n}
    (h0 : x ∈ V ∨ x ∈ W) (h1 : cycSucc x ∈ V ∨ cycSucc x ∈ W)
    (h2 : cycSucc (cycSucc x) ∈ V ∨ cycSucc (cycSucc x) ∈ W) :
    (x ∈ V ∧ cycSucc x ∈ W ∧ cycSucc (cycSucc x) ∈ V) ∨
      (x ∈ W ∧ cycSucc x ∈ V ∧ cycSucc (cycSucc x) ∈ W) := by
  rcases h0 with h0 | h0
  · have h1' : cycSucc x ∈ W := h1.resolve_left (hV x h0)
    exact Or.inl ⟨h0, h1', h2.resolve_right (hW _ h1')⟩
  · have h1' : cycSucc x ∈ V := h1.resolve_right (hW x h0)
    exact Or.inr ⟨h0, h1', h2.resolve_left (hV _ h1')⟩

/-! ### Edges with no three consecutive positions exist only for `3k ≤ n` -/

theorem three_mul_le_of_not_hasThree {k : ℕ} (V W : SGVert n k) (hdisj : Disjoint V.1 W.1)
    (h : ¬ HasThree V.1 W.1) : 3 * k ≤ n := by
  classical
  set D : Finset (Fin n) := (V.1 ∪ W.1)ᶜ with hD
  have hcardU : (V.1 ∪ W.1).card = 2 * k := by
    rw [Finset.card_union_of_disjoint hdisj, V.2.1, W.2.1]; ring
  have hcardD : D.card = n - 2 * k := by
    rw [hD, Finset.card_compl, Fintype.card_fin, hcardU]
  have hbij : Function.Bijective (cycSucc : Fin n → Fin n) :=
    (Finite.injective_iff_bijective).mp cycSucc_injective
  have hsum0 : ∑ i : Fin n, (if i ∈ D then 1 else 0) = D.card := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.card_eq_sum_ones]
  have hsum1 : ∀ f : Fin n → Fin n, Function.Bijective f →
      ∑ i : Fin n, (if f i ∈ D then 1 else 0) = D.card := by
    intro f hf
    rw [hf.sum_comp (fun i => if i ∈ D then 1 else 0)]
    exact hsum0
  have hbij2 : Function.Bijective (fun i : Fin n => cycSucc (cycSucc i)) := hbij.comp hbij
  have hle : ∀ i : Fin n, 1 ≤ (if i ∈ D then 1 else 0) + (if cycSucc i ∈ D then 1 else 0) +
      (if cycSucc (cycSucc i) ∈ D then 1 else 0) := by
    intro i
    by_contra hc
    have mem : ∀ y : Fin n, ¬ (y ∈ V.1 ∨ y ∈ W.1) → y ∈ D := fun y hy => by
      rw [hD, Finset.mem_compl, Finset.mem_union]; exact hy
    apply h
    refine ⟨i, ?_, ?_, ?_⟩
    · by_contra hm
      simp only [mem _ hm, ↓reduceIte] at hc
      omega
    · by_contra hm
      simp only [mem _ hm, ↓reduceIte] at hc
      omega
    · by_contra hm
      simp only [mem _ hm, ↓reduceIte] at hc
      omega
  have htot : n ≤ 3 * D.card := by
    calc n = ∑ _i : Fin n, 1 := by simp
      _ ≤ ∑ i : Fin n, ((if i ∈ D then 1 else 0) + (if cycSucc i ∈ D then 1 else 0) +
            (if cycSucc (cycSucc i) ∈ D then 1 else 0)) := Finset.sum_le_sum (fun i _ => hle i)
      _ = 3 * D.card := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum0, hsum1 cycSucc hbij, hsum1 _ hbij2]
        ring
  have hk : 2 * k ≤ n := by
    have := Finset.card_le_univ (V.1 ∪ W.1)
    rw [hcardU, Fintype.card_fin] at this
    exact this
  rw [hcardD] at htot
  omega

/-! ### Corollary 7.3 (level form), colouring form -/

theorem corL (d K : ℕ) (hd : 1 ≤ d) (hK : 2 ≤ K)
    (hbase : ∀ n, n = 2 * K + d → ∀ V W : SGVert n K, (SG n K).Adj V W → Interlacing V.1 W.1 →
      ((SG n K).deleteEdges {s(V, W)}).Colorable (d + 1))
    (hsmall : ∀ k, K < k → ∀ n, n = 2 * k + d → ∀ V W : SGVert n k, (SG n k).Adj V W →
      Interlacing V.1 W.1 → ¬ HasThree V.1 W.1 → ((SG n k).deleteEdges {s(V, W)}).Colorable (d + 1)) :
    ∀ k, K ≤ k → ∀ n, n = 2 * k + d → ∀ V W : SGVert n k, (SG n k).Adj V W → Interlacing V.1 W.1 →
      ((SG n k).deleteEdges {s(V, W)}).Colorable (d + 1) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact hbase
  | succ k hk ih =>
    intro n hn V W hadj hil
    by_cases h3 : HasThree V.1 W.1
    · obtain ⟨x, h0, h1, h2⟩ := h3
      rcases three_cases V.2.2 W.2.2 h0 h1 h2 with ⟨a, b, c⟩ | ⟨a, b, c⟩
      · obtain ⟨V', W', _, hV', hW', hadj', -, -, hcol⟩ :=
          lemmaC n (k + 1) V W x (by omega) (by omega) hadj a b c
        apply hcol
        have hil' : Interlacing V'.1 W'.1 := by
          rw [hV', hW']; exact interlacing_pre hadj.2 hil a b c (by omega)
        exact ih (n - 2) (by omega) V' W' hadj' hil'
      · obtain ⟨V', W', _, hV', hW', hadj', -, -, hcol⟩ :=
          lemmaC n (k + 1) W V x (by omega) (by omega) hadj.symm a b c
        have hil' : Interlacing V'.1 W'.1 := by
          rw [hV', hW']; exact interlacing_pre hadj.2.symm ⟨hil.2, hil.1⟩ a b c (by omega)
        have := hcol (d + 1) (ih (n - 2) (by omega) V' W' hadj' hil')
        rwa [Sym2.eq_swap] at this
    · exact hsmall (k + 1) (by omega) n hn V W hadj hil h3

end SGCrit
