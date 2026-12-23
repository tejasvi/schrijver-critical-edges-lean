import SGCrit.SixTools
import SGCrit.Lemma62

/-!
# Theorem 1.3: tools for the case analysis (Section 6 of the note)

Empty arcs can be ignored (`flip_congr0`, `flip_congr1`, `flip_congr2`), distinct patterns give distinct sets
(`flip_sel_eq`), membership of a position in `flip g` (`mem_flip_A0`, ...), alternation across a run of one element
(`alt_iff`), and the colourings of Lemmas 5.1 and 6.1 for flipped sets (`app51'`, `app61_3`, `app61_2`). The cases
themselves are in `SGCrit.SixB` ... `SGCrit.SixE`.
-/

namespace SGCrit

variable {n k : ℕ}

/-- Two distinct elements of `S` that fail `P` bound the size of `S.filter P`. -/
theorem card_filter_add_two {S : Finset (Fin n)} {P : Fin n → Prop} [DecidablePred P] {x y : Fin n}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (hPx : ¬ P x) (hPy : ¬ P y) : (S.filter P).card + 2 ≤ S.card := by
  have hsub : S.filter P ⊆ (S.erase x).erase y := by
    intro z hz
    rw [Finset.mem_filter] at hz
    exact Finset.mem_erase.mpr ⟨fun e => hPy (e ▸ hz.2), Finset.mem_erase.mpr ⟨fun e => hPx (e ▸ hz.2), hz.1⟩⟩
  have h1 := Finset.card_le_card hsub
  have h2 : y ∈ S.erase x := Finset.mem_erase.mpr ⟨fun e => hxy e.symm, hy⟩
  have h3 := Finset.card_erase_of_mem h2
  have h4 := Finset.card_erase_of_mem hx
  have h5 : 0 < (S.erase x).card := Finset.card_pos.mpr ⟨y, h2⟩
  omega

/-- An element of `S` that fails `P` bounds the size of `S.filter P`. -/
theorem card_filter_add_one {S : Finset (Fin n)} {P : Fin n → Prop} [DecidablePred P] {x : Fin n}
    (hx : x ∈ S) (hPx : ¬ P x) : (S.filter P).card + 1 ≤ S.card := by
  have hsub : S.filter P ⊆ S.erase x := by
    intro z hz
    rw [Finset.mem_filter] at hz
    exact Finset.mem_erase.mpr ⟨fun e => hPx (e ▸ hz.2), hz.1⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_erase_of_mem hx
  have h3 : 0 < S.card := Finset.card_pos.mpr ⟨x, hx⟩
  omega

namespace Norm6

variable (N : Norm6 n k)

theorem flip_congr0 (h : N.a = 1) (g₀ g₀' g₁ g₂ g₃ : Bool) : N.flip g₀ g₁ g₂ g₃ = N.flip g₀' g₁ g₂ g₃ := by
  ext x
  rw [N.mem_flip, N.mem_flip]
  by_cases hx : x ∈ N.V.1 ∪ N.W.1
  · have hxD := N.notD hx
    have hs : N.sel g₀ g₁ g₂ g₃ x = N.sel g₀' g₁ g₂ g₃ x := by
      unfold sel
      split_ifs <;> first | rfl | (exfalso; omega)
    rw [hs]
  · exact ⟨fun h' => absurd h'.1 hx, fun h' => absurd h'.1 hx⟩

theorem flip_congr1 (h : N.b = N.a + 1) (g₀ g₁ g₁' g₂ g₃ : Bool) : N.flip g₀ g₁ g₂ g₃ = N.flip g₀ g₁' g₂ g₃ := by
  ext x
  rw [N.mem_flip, N.mem_flip]
  by_cases hx : x ∈ N.V.1 ∪ N.W.1
  · have hxD := N.notD hx
    have hs : N.sel g₀ g₁ g₂ g₃ x = N.sel g₀ g₁' g₂ g₃ x := by
      unfold sel
      split_ifs <;> first | rfl | (exfalso; omega)
    rw [hs]
  · exact ⟨fun h' => absurd h'.1 hx, fun h' => absurd h'.1 hx⟩

theorem flip_congr2 (h : N.c = N.b + 1) (g₀ g₁ g₂ g₂' g₃ : Bool) : N.flip g₀ g₁ g₂ g₃ = N.flip g₀ g₁ g₂' g₃ := by
  ext x
  rw [N.mem_flip, N.mem_flip]
  by_cases hx : x ∈ N.V.1 ∪ N.W.1
  · have hxD := N.notD hx
    have hs : N.sel g₀ g₁ g₂ g₃ x = N.sel g₀ g₁ g₂' g₃ x := by
      unfold sel
      split_ifs <;> first | rfl | (exfalso; omega)
    rw [hs]
  · exact ⟨fun h' => absurd h'.1 hx, fun h' => absurd h'.1 hx⟩

/-- Equal flipped sets have the same pattern on every position of `V ∪ W`. -/
theorem flip_sel_eq {x : Fin n} (hx : x ∈ N.V.1 ∪ N.W.1) {g₀ g₁ g₂ g₃ h₀ h₁ h₂ h₃ : Bool}
    (h : N.flip g₀ g₁ g₂ g₃ = N.flip h₀ h₁ h₂ h₃) : N.sel g₀ g₁ g₂ g₃ x = N.sel h₀ h₁ h₂ h₃ x := by
  have e : x ∈ N.flip g₀ g₁ g₂ g₃ ↔ x ∈ N.flip h₀ h₁ h₂ h₃ := by rw [h]
  rw [N.mem_flip, N.mem_flip] at e
  have e' : (x ∈ N.V.1 ↔ N.sel g₀ g₁ g₂ g₃ x = true) ↔ (x ∈ N.V.1 ↔ N.sel h₀ h₁ h₂ h₃ x = true) :=
    ⟨fun h1 => (e.mp ⟨hx, h1⟩).2, fun h1 => (e.mpr ⟨hx, h1⟩).2⟩
  rw [Bool.eq_iff_iff]
  tauto

theorem mem_flip_A0 {g₀ g₁ g₂ g₃ : Bool} {x : Fin n} (h1 : 0 < x.val) (h2 : x.val < N.a) :
    x ∈ N.flip g₀ g₁ g₂ g₃ ↔ (x ∈ N.V.1 ↔ g₀ = true) := by
  have hx : x ∈ N.A0 := mem_arcSet.mpr ⟨h1, h2⟩
  rw [N.mem_flip, (N.sel_A0 x hx).2]
  exact ⟨fun h => h.2, fun h => ⟨(N.sel_A0 (g₀ := g₀) (g₁ := g₁) (g₂ := g₂) (g₃ := g₃) x hx).1, h⟩⟩

theorem mem_flip_A1 {g₀ g₁ g₂ g₃ : Bool} {x : Fin n} (h1 : N.a < x.val) (h2 : x.val < N.b) :
    x ∈ N.flip g₀ g₁ g₂ g₃ ↔ (x ∈ N.V.1 ↔ g₁ = true) := by
  have hx : x ∈ N.A1 := mem_arcSet.mpr ⟨h1, h2⟩
  rw [N.mem_flip, (N.sel_A1 x hx).2]
  exact ⟨fun h => h.2, fun h => ⟨(N.sel_A1 (g₀ := g₀) (g₁ := g₁) (g₂ := g₂) (g₃ := g₃) x hx).1, h⟩⟩

theorem mem_flip_A2 {g₀ g₁ g₂ g₃ : Bool} {x : Fin n} (h1 : N.b < x.val) (h2 : x.val < N.c) :
    x ∈ N.flip g₀ g₁ g₂ g₃ ↔ (x ∈ N.V.1 ↔ g₂ = true) := by
  have hx : x ∈ N.A2 := mem_arcSet.mpr ⟨h1, h2⟩
  rw [N.mem_flip, (N.sel_A2 x hx).2]
  exact ⟨fun h => h.2, fun h => ⟨(N.sel_A2 (g₀ := g₀) (g₁ := g₁) (g₂ := g₂) (g₃ := g₃) x hx).1, h⟩⟩

theorem mem_flip_A3 {g₀ g₁ g₂ g₃ : Bool} {x : Fin n} (h1 : N.c < x.val) :
    x ∈ N.flip g₀ g₁ g₂ g₃ ↔ (x ∈ N.V.1 ↔ g₃ = true) := by
  have hx : x ∈ N.A3 := mem_arcSet.mpr ⟨h1, x.isLt⟩
  rw [N.mem_flip, (N.sel_A3 x hx).2]
  exact ⟨fun h => h.2, fun h => ⟨(N.sel_A3 (g₀ := g₀) (g₁ := g₁) (g₂ := g₂) (g₃ := g₃) x hx).1, h⟩⟩

/-- Alternation across a position `d ∈ D` whose two neighbours lie in `V ∪ W`. -/
theorem alt_iff {d : Fin n} (hd : d ∉ N.V.1 ∪ N.W.1) (hp : cycPred d ∈ N.V.1 ∪ N.W.1)
    (hq : cycSucc d ∈ N.V.1 ∪ N.W.1) : (cycPred d ∈ N.V.1 ↔ cycSucc d ∉ N.V.1) := by
  have hn3 : 3 ≤ n := by have := N.n_ge; omega
  have halt := N.inter.alt_nbr hn3 hd hq
  constructor
  · intro h h'
    exact Finset.disjoint_left.mp N.hd h' (halt.1 h)
  · intro h
    by_contra h'
    have hW : cycPred d ∈ N.W.1 := by
      rcases Finset.mem_union.mp hp with h'' | h''
      · exact absurd h'' h'
      · exact h''
    exact h (halt.2 hW)

theorem v_or_w {x : Fin n} (hx : x ∈ N.V.1 ∪ N.W.1) : x ∉ N.V.1 → x ∈ N.W.1 := fun h => by
  rcases Finset.mem_union.mp hx with h' | h'
  · exact absurd h' h
  · exact h'

/-- Lemma 5.1 for a special edge `{X, Y}`, with `c ∈ D` whose two neighbours lie in the same end. -/
theorem app51' {X Y : Finset (Fin n)} (hXY : IsSpecialPair k N.V.1 N.W.1 X Y)
    (honly : ∀ X' Y' : Finset (Fin n), IsSpecialPair k N.V.1 N.W.1 X' Y' →
      X' = N.V.1 ∨ X' = N.W.1 ∨ X' = X ∨ X' = Y)
    (c : Fin n) (hc : c ∉ N.V.1 ∪ N.W.1) (hp : cycPred c ∈ N.V.1 ∪ N.W.1) (hq : cycSucc c ∈ N.V.1 ∪ N.W.1)
    (hsame : cycPred c ∈ X ↔ cycSucc c ∈ X) :
    ((SG n k).deleteEdges {s(N.V, N.W)}).Colorable 5 := by
  rw [← N.five]
  have hcV : c ∉ N.V.1 := fun h => hc (Finset.mem_union_left _ h)
  have hcW : c ∉ N.W.1 := fun h => hc (Finset.mem_union_right _ h)
  have hpairs : ∀ X' Y' : Finset (Fin n), IsSpecialPair k N.V.1 N.W.1 X' Y' →
      (X' = N.V.1 ∧ Y' = N.W.1) ∨ (X' = N.W.1 ∧ Y' = N.V.1) ∨ (X' = X ∧ Y' = Y) ∨ (X' = Y ∧ Y' = X) :=
    fun X' Y' hs => pair_of_left N.hd hXY hs (honly X' Y' hs)
  have hpred : ∀ x : Fin n, cycSucc x = c → x = cycPred c := fun x hx => by rw [← hx, cycPred_cycSucc]
  have hY : ∀ x, x ∈ N.V.1 ∪ N.W.1 → x ∉ X → x ∈ Y := fun x h1 h2 =>
    (hXY.mem_right N.V.2.1 N.W.2.1 N.hd).mpr ⟨h1, h2⟩
  by_cases hin : cycPred c ∈ X
  · refine lemma51 n k N.V N.W Y X c N.hadj hXY.symm ?_ hcV hcW
      (fun x hx => by rw [hpred x hx]; exact hin) (hsame.mp hin)
    intro X' Y' hs
    rcases hpairs X' Y' hs with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
  · exact lemma51 n k N.V N.W X Y c N.hadj hXY hpairs hcV hcW
      (fun x hx => by rw [hpred x hx]; exact hY _ hp hin) (hY _ hq (fun h => hin (hsame.mpr h)))

/-- Lemma 6.1 with three special edges: `e₀` and `e₁` coloured `c`, `e₂` coloured `c'`. -/
theorem app61_3 {Z0 Z1 Z2 Y0 Y1 Y2 : Finset (Fin n)} {c c' : Fin n}
    (hs0 : IsSpecialPair k N.V.1 N.W.1 Z0 Y0) (hs1 : IsSpecialPair k N.V.1 N.W.1 Z1 Y1)
    (hs2 : IsSpecialPair k N.V.1 N.W.1 Z2 Y2)
    (h01 : Z0 ≠ Z1) (h02 : Z0 ≠ Z2) (h12 : Z1 ≠ Z2)
    (h0y1 : Z0 ≠ Y1) (h0y2 : Z0 ≠ Y2) (h1y0 : Z1 ≠ Y0) (h1y2 : Z1 ≠ Y2) (h2y0 : Z2 ≠ Y0) (h2y1 : Z2 ≠ Y1)
    (honly : ∀ X' Y' : Finset (Fin n), IsSpecialPair k N.V.1 N.W.1 X' Y' →
      X' = N.V.1 ∨ X' = N.W.1 ∨ X' = Z0 ∨ X' = Y0 ∨ X' = Z1 ∨ X' = Y1 ∨ X' = Z2 ∨ X' = Y2)
    (hcD : c ∉ N.V.1 ∪ N.W.1) (hc'D : c' ∉ N.V.1 ∪ N.W.1)
    (hn0 : cycPred c ∈ Y0 ∧ cycSucc c ∈ Y0) (hn1 : cycPred c ∈ Y1 ∧ cycSucc c ∈ Y1)
    (hn2 : cycPred c' ∈ Y2 ∧ cycSucc c' ∈ Y2)
    (hT02 : ((Y0 ∩ Y2).filter (fun x => cycSucc x ≠ c ∧ x ≠ cycSucc c ∧ cycSucc x ≠ c' ∧ x ≠ cycSucc c')).card
      < k - 2)
    (hT12 : ((Y1 ∩ Y2).filter (fun x => cycSucc x ≠ c ∧ x ≠ cycSucc c ∧ cycSucc x ≠ c' ∧ x ≠ cycSucc c')).card
      < k - 2) :
    ((SG n k).deleteEdges {s(N.V, N.W)}).Colorable 5 := by
  rw [← N.five]
  have hpred : ∀ x d : Fin n, cycSucc x = d → x = cycPred d := fun x d hx => by rw [← hx, cycPred_cycSucc]
  have hsymm : ∀ (A B : Finset (Fin n)) (d d' : Fin n),
      ((A ∩ B).filter (fun x => cycSucc x ≠ d ∧ x ≠ cycSucc d ∧ cycSucc x ≠ d' ∧ x ≠ cycSucc d')).card =
      ((B ∩ A).filter (fun x => cycSucc x ≠ d' ∧ x ≠ cycSucc d' ∧ cycSucc x ≠ d ∧ x ≠ cycSucc d)).card := by
    intro A B d d'
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_inter]
    tauto
  refine lemma61 n k N.V N.W (Fin 3) (fun i => if i.val = 0 then Z0 else if i.val = 1 then Z1 else Z2)
    (fun i => if i.val = 0 then Y0 else if i.val = 1 then Y1 else Y2)
    (fun i => if i.val = 2 then c' else c) c c' N.hadj ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    fin_cases i <;> simp [hs0, hs1, hs2]
  · intro i j h
    have h10 := Ne.symm h01
    have h20 := Ne.symm h02
    have h21 := Ne.symm h12
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> tauto
  · intro X' Y' hs
    rcases honly X' Y' hs with h | h | h | h | h | h | h | h
    · exact Or.inl ⟨h, by subst h; exact (right_unique N.hd (vw_special N.hd) hs).symm⟩
    · exact Or.inr (Or.inl ⟨h, by subst h; exact (right_unique N.hd (vw_special N.hd).symm hs).symm⟩)
    · subst h
      exact Or.inr (Or.inr ⟨0, Or.inl ⟨rfl, (right_unique N.hd hs0 hs).symm⟩⟩)
    · subst h
      exact Or.inr (Or.inr ⟨0, Or.inr ⟨rfl, (right_unique N.hd hs0.symm hs).symm⟩⟩)
    · subst h
      exact Or.inr (Or.inr ⟨1, Or.inl ⟨rfl, (right_unique N.hd hs1 hs).symm⟩⟩)
    · subst h
      exact Or.inr (Or.inr ⟨1, Or.inr ⟨rfl, (right_unique N.hd hs1.symm hs).symm⟩⟩)
    · subst h
      exact Or.inr (Or.inr ⟨2, Or.inl ⟨rfl, (right_unique N.hd hs2 hs).symm⟩⟩)
    · subst h
      exact Or.inr (Or.inr ⟨2, Or.inr ⟨rfl, (right_unique N.hd hs2.symm hs).symm⟩⟩)
  · intro i
    fin_cases i <;> simp
  · intro i
    have h1 : c ∉ N.V.1 ∧ c ∉ N.W.1 := ⟨fun h => hcD (Finset.mem_union_left _ h),
      fun h => hcD (Finset.mem_union_right _ h)⟩
    have h2 : c' ∉ N.V.1 ∧ c' ∉ N.W.1 := ⟨fun h => hc'D (Finset.mem_union_left _ h),
      fun h => hc'D (Finset.mem_union_right _ h)⟩
    fin_cases i <;> simp [h1, h2]
  · intro i
    fin_cases i
    · exact ⟨fun x hx => by simp only at hx ⊢; rw [hpred x c hx]; exact hn0.1, hn0.2⟩
    · exact ⟨fun x hx => by simp only at hx ⊢; rw [hpred x c hx]; exact hn1.1, hn1.2⟩
    · exact ⟨fun x hx => by simp only at hx ⊢; rw [hpred x c' hx]; exact hn2.1, hn2.2⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · exact hT02
    · exact hT12
    · rw [hsymm]
      exact hT02
    · rw [hsymm]
      exact hT12

/-- Lemma 6.1 with two special edges, coloured `c` and `c'`. -/
theorem app61_2 {Z0 Z1 Y0 Y1 : Finset (Fin n)} {c c' : Fin n}
    (hs0 : IsSpecialPair k N.V.1 N.W.1 Z0 Y0) (hs1 : IsSpecialPair k N.V.1 N.W.1 Z1 Y1)
    (h01 : Z0 ≠ Z1) (h0y1 : Z0 ≠ Y1) (h1y0 : Z1 ≠ Y0)
    (honly : ∀ X' Y' : Finset (Fin n), IsSpecialPair k N.V.1 N.W.1 X' Y' →
      X' = N.V.1 ∨ X' = N.W.1 ∨ X' = Z0 ∨ X' = Y0 ∨ X' = Z1 ∨ X' = Y1)
    (hcD : c ∉ N.V.1 ∪ N.W.1) (hc'D : c' ∉ N.V.1 ∪ N.W.1)
    (hn0 : cycPred c ∈ Y0 ∧ cycSucc c ∈ Y0) (hn1 : cycPred c' ∈ Y1 ∧ cycSucc c' ∈ Y1)
    (hT : ((Y0 ∩ Y1).filter (fun x => cycSucc x ≠ c ∧ x ≠ cycSucc c ∧ cycSucc x ≠ c' ∧ x ≠ cycSucc c')).card
      < k - 2) :
    ((SG n k).deleteEdges {s(N.V, N.W)}).Colorable 5 := by
  rw [← N.five]
  have hpred : ∀ x d : Fin n, cycSucc x = d → x = cycPred d := fun x d hx => by rw [← hx, cycPred_cycSucc]
  have hsymm : ((Y1 ∩ Y0).filter (fun x => cycSucc x ≠ c' ∧ x ≠ cycSucc c' ∧ cycSucc x ≠ c ∧
      x ≠ cycSucc c)).card =
      ((Y0 ∩ Y1).filter (fun x => cycSucc x ≠ c ∧ x ≠ cycSucc c ∧ cycSucc x ≠ c' ∧ x ≠ cycSucc c')).card := by
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_inter]
    tauto
  refine lemma61 n k N.V N.W (Fin 2) (fun i => if i.val = 0 then Z0 else Z1)
    (fun i => if i.val = 0 then Y0 else Y1) (fun i => if i.val = 0 then c else c') c c' N.hadj ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    fin_cases i <;> simp [hs0, hs1]
  · intro i j h
    have h10 := Ne.symm h01
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> tauto
  · intro X' Y' hs
    rcases honly X' Y' hs with h | h | h | h | h | h
    · exact Or.inl ⟨h, by subst h; exact (right_unique N.hd (vw_special N.hd) hs).symm⟩
    · exact Or.inr (Or.inl ⟨h, by subst h; exact (right_unique N.hd (vw_special N.hd).symm hs).symm⟩)
    · subst h
      exact Or.inr (Or.inr ⟨0, Or.inl ⟨rfl, (right_unique N.hd hs0 hs).symm⟩⟩)
    · subst h
      exact Or.inr (Or.inr ⟨0, Or.inr ⟨rfl, (right_unique N.hd hs0.symm hs).symm⟩⟩)
    · subst h
      exact Or.inr (Or.inr ⟨1, Or.inl ⟨rfl, (right_unique N.hd hs1 hs).symm⟩⟩)
    · subst h
      exact Or.inr (Or.inr ⟨1, Or.inr ⟨rfl, (right_unique N.hd hs1.symm hs).symm⟩⟩)
  · intro i
    fin_cases i <;> simp
  · intro i
    have h1 : c ∉ N.V.1 ∧ c ∉ N.W.1 := ⟨fun h => hcD (Finset.mem_union_left _ h),
      fun h => hcD (Finset.mem_union_right _ h)⟩
    have h2 : c' ∉ N.V.1 ∧ c' ∉ N.W.1 := ⟨fun h => hc'D (Finset.mem_union_left _ h),
      fun h => hc'D (Finset.mem_union_right _ h)⟩
    fin_cases i <;> simp [h1, h2]
  · intro i
    fin_cases i
    · exact ⟨fun x hx => by simp only at hx ⊢; rw [hpred x c hx]; exact hn0.1, hn0.2⟩
    · exact ⟨fun x hx => by simp only at hx ⊢; rw [hpred x c' hx]; exact hn1.1, hn1.2⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · exact hT
    · rw [hsymm]
      exact hT

end Norm6

end SGCrit
