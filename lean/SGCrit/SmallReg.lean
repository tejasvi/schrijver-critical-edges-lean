import SGCrit.CorL

/-!
# At `k = d`, an interlacing edge with no three consecutive positions has a regular end

If `VW` is an interlacing edge of `SG(3k,k)` (so `d = k`) with no three cyclically consecutive positions in
`V ∪ W`, then every three cyclically consecutive positions contain exactly one position outside `V ∪ W`, and
interlacing forces one of the other two into `V`; so `V` is regular (`isRegular_of_noThree_eq`). Theorem 1.1
then colours `SG(3k,k) - VW`, which settles the small shapes at the top level `k = d`.
-/

namespace SGCrit

variable {n : ℕ}

theorem fwd_cycSucc_cycSucc (x : Fin n) (hn : 3 ≤ n) : fwd x (cycSucc (cycSucc x)) = 2 := by
  have := x.isLt
  rw [fwd_eq, cycSucc_val', cycSucc_val']
  split_ifs <;> omega

theorem eq_cycSucc_of_fwd_one {x y : Fin n} (h : fwd x y = 1) : y = cycSucc x := by
  have := x.isLt; have := y.isLt
  apply Fin.ext
  rw [fwd_eq] at h
  rw [cycSucc_val']
  split_ifs at h ⊢ <;> omega

theorem isRegular_of_noThree_eq {k : ℕ} (V W : SGVert n k) (hdisj : Disjoint V.1 W.1)
    (hil : Interlacing V.1 W.1) (h : ¬ HasThree V.1 W.1) (hn : n = 3 * k) (hk : 1 ≤ k) : IsRegular V.1 := by
  classical
  have hn3 : 3 ≤ n := by omega
  set D : Finset (Fin n) := (V.1 ∪ W.1)ᶜ with hD
  have hcardU : (V.1 ∪ W.1).card = 2 * k := by
    rw [Finset.card_union_of_disjoint hdisj, V.2.1, W.2.1]; ring
  have hcardD : D.card = k := by
    rw [hD, Finset.card_compl, Fintype.card_fin, hcardU]; omega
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
  set f : Fin n → ℕ := fun i => (if i ∈ D then 1 else 0) + (if cycSucc i ∈ D then 1 else 0) +
      (if cycSucc (cycSucc i) ∈ D then 1 else 0) with hf
  have mem : ∀ y : Fin n, ¬ (y ∈ V.1 ∨ y ∈ W.1) → y ∈ D := fun y hy => by
    rw [hD, Finset.mem_compl, Finset.mem_union]; exact hy
  have memD : ∀ y : Fin n, y ∈ D → ¬ (y ∈ V.1 ∨ y ∈ W.1) := fun y hy => by
    rw [hD, Finset.mem_compl, Finset.mem_union] at hy; exact hy
  have hle : ∀ i : Fin n, 1 ≤ f i := by
    intro i
    by_contra hc
    apply h
    refine ⟨i, ?_, ?_, ?_⟩
    · by_contra hm
      simp only [hf, mem _ hm, ↓reduceIte] at hc
      omega
    · by_contra hm
      simp only [hf, mem _ hm, ↓reduceIte] at hc
      omega
    · by_contra hm
      simp only [hf, mem _ hm, ↓reduceIte] at hc
      omega
  have htot : ∑ i : Fin n, f i = ∑ _i : Fin n, 1 := by
    have e1 : ∑ i : Fin n, f i = 3 * k := by
      simp only [hf]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum0, hsum1 cycSucc hbij, hsum1 _ hbij2, hcardD]
      ring
    rw [e1]
    simp [hn]
  have hone : ∀ i : Fin n, f i = 1 := by
    intro i
    have := (Finset.sum_eq_sum_iff_of_le (fun i _ => hle i)).mp htot.symm i (Finset.mem_univ _)
    exact this.symm
  intro i
  by_contra hreg
  simp only [not_or] at hreg
  obtain ⟨h0, h1, h2⟩ := hreg
  have hfi := hone i
  simp only [hf] at hfi
  by_cases hi : i ∈ D
  · -- then `i + 1` and `i + 2` are in `W`
    have h1D : cycSucc i ∉ D := by intro hm; simp only [hi, hm, ↓reduceIte] at hfi; omega
    have h2D : cycSucc (cycSucc i) ∉ D := by intro hm; simp only [hi, hm, ↓reduceIte] at hfi; omega
    have hw1 : cycSucc i ∈ W.1 := by
      by_contra hc; exact h1D (mem _ (by rintro (h | h) <;> [exact h1 h; exact hc h]))
    have hw2 : cycSucc (cycSucc i) ∈ W.1 := by
      by_contra hc; exact h2D (mem _ (by rintro (h | h) <;> [exact h2 h; exact hc h]))
    exact W.2.2 _ hw1 hw2
  · have hiW : i ∈ W.1 := by
      by_contra hc; exact hi (mem _ (by rintro (h | h) <;> [exact h0 h; exact hc h]))
    by_cases hi1 : cycSucc i ∈ D
    · have h2D : cycSucc (cycSucc i) ∉ D := by intro hm; simp only [hi, hi1, hm, ↓reduceIte] at hfi; omega
      have hw2 : cycSucc (cycSucc i) ∈ W.1 := by
        by_contra hc; exact h2D (mem _ (by rintro (h | h) <;> [exact h2 h; exact hc h]))
      have hne : i ≠ cycSucc (cycSucc i) := by
        intro e
        have := fwd_cycSucc_cycSucc i hn3
        rw [← e] at this
        simp [fwd] at this
      obtain ⟨x, hxV, hx1, hx2⟩ := hil.2 i hiW _ hw2 hne
      rw [fwd_cycSucc_cycSucc i hn3] at hx2
      have : x = cycSucc i := eq_cycSucc_of_fwd_one (by omega)
      rw [this] at hxV
      exact (memD _ hi1) (Or.inl hxV)
    · have hw1 : cycSucc i ∈ W.1 := by
        by_contra hc; exact hi1 (mem _ (by rintro (h | h) <;> [exact h1 h; exact hc h]))
      exact W.2.2 _ hiW hw1

end SGCrit
