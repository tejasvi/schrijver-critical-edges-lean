import SGCrit.GaleComb

/-!
# The sign blocks of a sign vector

A sign vector `(P, N)` of length `n` is read as a word `wd P N` of signs, position by position. `st w t` is the state after
the positions `0, …, t - 1`: the number of sign blocks read so far (the length of a longest alternating subsequence) and the
last sign.

* `st_mono`: if the word `w'` extends `w`, it has more blocks, or as many blocks and the same last sign.
* `st_flip`: changing all signs keeps the number of blocks and changes the last sign.
* `exists_pair`: a sign vector with at least `2k` blocks contains an interlacing edge `VW` of `SG(n,k)` with `V ⊆ P` and
  `W ⊆ N`; `V` and `W` consist of the first positions of the blocks (`Chg`), and the lemma `extract` does the rest.
-/

namespace SGCrit.Fan

/-- Read one more position: the state is the number of sign blocks so far and the last sign. -/
def step (s : ℕ × Bool) : Option Bool → ℕ × Bool
  | none => s
  | some b => if 1 ≤ s.1 ∧ s.2 = b then s else (s.1 + 1, b)

theorem step_same {s : ℕ × Bool} {b : Bool} (h : 1 ≤ s.1 ∧ s.2 = b) : step s (some b) = s := ite_eq_left h

theorem step_new {s : ℕ × Bool} {b : Bool} (h : ¬ (1 ≤ s.1 ∧ s.2 = b)) : step s (some b) = (s.1 + 1, b) :=
  ite_eq_right h

/-- The state after reading the positions `0, …, t - 1` of the word `w`. -/
def st (w : ℕ → Option Bool) : ℕ → ℕ × Bool
  | 0 => (0, true)
  | t + 1 => step (st w t) (w t)

theorem st_succ (w : ℕ → Option Bool) (t : ℕ) : st w (t + 1) = step (st w t) (w t) := rfl

theorem step_mono {s s' : ℕ × Bool} (h : s.1 < s'.1 ∨ (s.1 = s'.1 ∧ s.2 = s'.2)) {o o' : Option Bool}
    (ho : ∀ b, o = some b → o' = some b) :
    (step s o).1 < (step s' o').1 ∨ ((step s o).1 = (step s' o').1 ∧ (step s o).2 = (step s' o').2) := by
  have hle : s.1 ≤ s'.1 := by rcases h with h | ⟨h, -⟩ <;> omega
  cases o with
  | none =>
    cases o' with
    | none => exact h
    | some b =>
      by_cases h1 : 1 ≤ s'.1 ∧ s'.2 = b
      · rw [step_same h1]
        exact h
      · rw [step_new h1]
        exact Or.inl (Nat.lt_succ_of_le hle)
  | some b =>
    rw [ho b rfl]
    by_cases h1 : 1 ≤ s.1 ∧ s.2 = b
    · rw [step_same h1]
      by_cases h2 : 1 ≤ s'.1 ∧ s'.2 = b
      · rw [step_same h2]
        exact h
      · rw [step_new h2]
        exact Or.inl (Nat.lt_succ_of_le hle)
    · rw [step_new h1]
      by_cases h2 : 1 ≤ s'.1 ∧ s'.2 = b
      · rw [step_same h2]
        rcases h with h3 | ⟨h3, h4⟩
        · rcases Nat.lt_or_ge (s.1 + 1) s'.1 with h5 | h5
          · exact Or.inl h5
          · exact Or.inr ⟨le_antisymm h3 h5, h2.2.symm⟩
        · exact absurd ⟨by omega, h4.trans h2.2⟩ h1
      · rw [step_new h2]
        rcases h with h3 | ⟨h3, -⟩
        · exact Or.inl (Nat.succ_lt_succ h3)
        · exact Or.inr ⟨congrArg (· + 1) h3, rfl⟩

/-- If `w'` extends `w`, it has more blocks, or as many blocks and the same last sign. -/
theorem st_mono {w w' : ℕ → Option Bool} (h : ∀ t b, w t = some b → w' t = some b) (t : ℕ) :
    (st w t).1 < (st w' t).1 ∨ ((st w t).1 = (st w' t).1 ∧ (st w t).2 = (st w' t).2) := by
  induction t with
  | zero => exact Or.inr ⟨rfl, rfl⟩
  | succ t ih => exact step_mono ih (h t)

/-- Changing all signs keeps the number of blocks and changes the last sign. -/
theorem st_flip {w w' : ℕ → Option Bool} (h : ∀ t, w' t = (w t).map not) (t : ℕ) :
    (st w' t).1 = (st w t).1 ∧ (1 ≤ (st w t).1 → (st w' t).2 = !(st w t).2) := by
  induction t with
  | zero => exact ⟨rfl, fun h1 => absurd h1 (Nat.not_succ_le_zero 0)⟩
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [st_succ, st_succ, h t]
    cases w t with
    | none => exact ⟨h1, h2⟩
    | some b =>
      show (step (st w' t) (some !b)).1 = (step (st w t) (some b)).1 ∧
        (1 ≤ (step (st w t) (some b)).1 → (step (st w' t) (some !b)).2 = !(step (st w t) (some b)).2)
      by_cases h3 : 1 ≤ (st w t).1 ∧ (st w t).2 = b
      · rw [step_same h3, step_same ⟨by omega, by rw [h2 h3.1, h3.2]⟩]
        exact ⟨h1, h2⟩
      · have h4 : ¬ (1 ≤ (st w' t).1 ∧ (st w' t).2 = !b) := by
          rintro ⟨h5, h6⟩
          have h7 : 1 ≤ (st w t).1 := by omega
          rw [h2 h7] at h6
          exact h3 ⟨h7, Bool.not_inj h6⟩
        rw [step_new h3, step_new h4]
        exact ⟨congrArg (· + 1) h1, fun _ => rfl⟩

theorem step_fst_le (s : ℕ × Bool) (o : Option Bool) : s.1 ≤ (step s o).1 := by
  cases o with
  | none => exact le_rfl
  | some b =>
    by_cases h : 1 ≤ s.1 ∧ s.2 = b
    · rw [step_same h]
    · rw [step_new h]
      exact Nat.le_succ _

theorem one_le_st {w : ℕ → Option Bool} {r : ℕ} {b : Bool} (hr : w r = some b) (t : ℕ) (ht : r < t) :
    1 ≤ (st w t).1 := by
  induction t with
  | zero => exact absurd ht (Nat.not_lt_zero r)
  | succ t ih =>
    rw [st_succ]
    rcases Nat.lt_or_ge r t with h1 | h1
    · exact (ih h1).trans (step_fst_le _ _)
    · obtain rfl : r = t := by omega
      rw [hr]
      by_cases h : 1 ≤ (st w r).1 ∧ (st w r).2 = b
      · rw [step_same h]
        exact h.1
      · rw [step_new h]
        exact Nat.succ_le_succ (Nat.zero_le _)

/-! ### The first positions of the blocks -/

/-- A new block starts at the position `t`. -/
def Chg (w : ℕ → Option Bool) (t : ℕ) : Prop := ∃ b, w t = some b ∧ ¬ (1 ≤ (st w t).1 ∧ (st w t).2 = b)

theorem st_of_chg {w : ℕ → Option Bool} {t : ℕ} {b : Bool} (h : Chg w t) (hb : w t = some b) :
    st w (t + 1) = ((st w t).1 + 1, b) := by
  obtain ⟨b', h1, h2⟩ := h
  obtain rfl : b' = b := Option.some.inj (h1.symm.trans hb)
  rw [st_succ, h1, step_new h2]

theorem st_of_not_chg {w : ℕ → Option Bool} {t : ℕ} (h : ¬ Chg w t) : st w (t + 1) = st w t := by
  rw [st_succ]
  cases hw : w t with
  | none => rfl
  | some b =>
    apply step_same
    by_contra h1
    exact h ⟨b, hw, h1⟩

theorem card_chg (w : ℕ → Option Bool) [DecidablePred (Chg w)] (t : ℕ) :
    ((Finset.range t).filter (Chg w)).card = (st w t).1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases h : Chg w t
    · obtain ⟨b, hb, -⟩ := id h
      rw [ite_eq_left h, Finset.card_insert_of_notMem (fun h1 => ?_), ih, st_of_chg h hb]
      exact absurd (Finset.mem_range.mp (Finset.mem_filter.mp h1).1) (lt_irrefl t)
    · rw [ite_eq_right h, ih, st_of_not_chg h]

theorem st_const {w : ℕ → Option Bool} {a j : ℕ} (haj : a ≤ j) (h : ∀ l, a ≤ l → l < j → ¬ Chg w l) :
    st w j = st w a := by
  induction j, haj using Nat.le_induction with
  | base => rfl
  | succ j haj ih =>
    rw [st_of_not_chg (h j haj (Nat.lt_succ_self j))]
    exact ih (fun l h1 h2 => h l h1 (Nat.lt_succ_of_lt h2))

/-- Consecutive blocks have different signs. -/
theorem chg_alt {w : ℕ → Option Bool} {g g' : ℕ} (hg : Chg w g) (hg' : Chg w g') (hlt : g < g')
    (hbt : ∀ l, g < l → l < g' → ¬ Chg w l) : w g ≠ w g' := by
  obtain ⟨b, hb, -⟩ := id hg
  obtain ⟨b', hb', h1⟩ := id hg'
  rw [st_const (Nat.succ_le_of_lt hlt) (fun l h2 h3 => hbt l (Nat.lt_of_succ_le h2) h3), st_of_chg hg hb] at h1
  rw [hb, hb']
  intro h2
  exact h1 ⟨Nat.succ_le_succ (Nat.zero_le _), Option.some.inj h2⟩

/-! ### The word of a sign vector -/

variable {n : ℕ}

/-- The sign of the position `t` in the sign vector `(P, N)`. -/
def wd (P N : Finset (Fin n)) (t : ℕ) : Option Bool :=
  if h : t < n then (if (⟨t, h⟩ : Fin n) ∈ P then some true else if (⟨t, h⟩ : Fin n) ∈ N then some false else none)
  else none

theorem wd_eq_true {P N : Finset (Fin n)} {x : Fin n} : wd P N x.val = some true ↔ x ∈ P := by
  unfold wd
  rw [dite_eq_left x.isLt]
  by_cases h1 : x ∈ P
  · simp [h1]
  · by_cases h2 : x ∈ N
    · simp [h1, h2]
    · simp [h1, h2]

theorem wd_eq_false {P N : Finset (Fin n)} (hd : Disjoint P N) {x : Fin n} : wd P N x.val = some false ↔ x ∈ N := by
  unfold wd
  rw [dite_eq_left x.isLt]
  by_cases h1 : x ∈ P
  · have h2 : x ∉ N := Finset.disjoint_left.mp hd h1
    simp [h1, h2]
  · by_cases h2 : x ∈ N
    · simp [h1, h2]
    · simp [h1, h2]

theorem wd_lt {P N : Finset (Fin n)} {t : ℕ} {b : Bool} (h : wd P N t = some b) : t < n := by
  by_contra h1
  unfold wd at h
  rw [dite_eq_right h1] at h
  cases h

theorem wd_mono {P N P' N' : Finset (Fin n)} (hP : P ⊆ P') (hN : N ⊆ N') (hd : Disjoint P' N') (t : ℕ) (b : Bool)
    (h : wd P N t = some b) : wd P' N' t = some b := by
  have hd0 : Disjoint P N := Finset.disjoint_of_subset_left hP (Finset.disjoint_of_subset_right hN hd)
  obtain ⟨x, rfl⟩ : ∃ x : Fin n, t = x.val := ⟨⟨t, wd_lt h⟩, rfl⟩
  cases b with
  | true => exact wd_eq_true.mpr (hP (wd_eq_true.mp h))
  | false => exact (wd_eq_false hd).mpr (hN ((wd_eq_false hd0).mp h))

theorem wd_swap {P N : Finset (Fin n)} (hd : Disjoint P N) (t : ℕ) : wd N P t = (wd P N t).map not := by
  by_cases ht : t < n
  · obtain ⟨x, rfl⟩ : ∃ x : Fin n, t = x.val := ⟨⟨t, ht⟩, rfl⟩
    by_cases h1 : x ∈ P
    · rw [wd_eq_true.mpr h1, (wd_eq_false hd.symm).mpr h1]
      rfl
    · by_cases h2 : x ∈ N
      · rw [(wd_eq_false hd).mpr h2, wd_eq_true.mpr h2]
        rfl
      · unfold wd
        rw [dite_eq_left x.isLt, dite_eq_left x.isLt]
        simp [h1, h2]
  · unfold wd
    rw [dite_eq_right ht, dite_eq_right ht]
    rfl

/-- The number of sign blocks of a sign vector. -/
def blk (P N : Finset (Fin n)) : ℕ := (st (wd P N) n).1

theorem one_le_blk {P N : Finset (Fin n)} (hd : Disjoint P N) (h : (P ∪ N).Nonempty) : 1 ≤ blk P N := by
  obtain ⟨x, hx⟩ := h
  rcases Finset.mem_union.mp hx with h1 | h1
  · exact one_le_st (wd_eq_true.mpr h1) n x.isLt
  · exact one_le_st ((wd_eq_false hd).mpr h1) n x.isLt

/-- A sign vector with at least `2k` sign blocks contains an interlacing edge of `SG(n,k)`. -/
theorem exists_pair {k : ℕ} (hk : 1 ≤ k) {P N : Finset (Fin n)} (hd : Disjoint P N) (h : 2 * k ≤ blk P N) :
    ∃ V W : SGVert n k, (SG n k).Adj V W ∧ Interlacing V.1 W.1 ∧ V.1 ⊆ P ∧ W.1 ⊆ N := by
  classical
  have hcard : (Finset.univ.filter (fun i : Fin n => Chg (wd P N) i.val)).card = blk P N := by
    unfold blk
    rw [← card_chg, ← Finset.card_image_of_injective _ Fin.val_injective]
    congr 1
    ext t
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.isLt, hx⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨t, h1⟩, h2, rfl⟩
  have hG : ∀ i, i ∈ Finset.univ.filter (fun i : Fin n => Chg (wd P N) i.val) ↔ Chg (wd P N) i.val := fun i => by
    rw [Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ i)
  obtain ⟨V, W, hadj, hint, hV, hW⟩ := extract hk (fun i => i ∈ P)
    (Finset.univ.filter (fun i : Fin n => Chg (wd P N) i.val)) (by rw [hcard]; exact h) (by
      intro g hg g' hg' hlt hbt hiff
      rw [hG] at hg hg'
      apply chg_alt hg hg' (Fin.lt_def.mp hlt)
      · intro l h1 h2 h3
        have hl : l < n := lt_trans h2 g'.isLt
        exact hbt ⟨l, hl⟩ ((hG _).mpr h3) ⟨Fin.lt_def.mpr h1, Fin.lt_def.mpr h2⟩
      · by_cases h1 : g ∈ P
        · rw [wd_eq_true.mpr h1, wd_eq_true.mpr (hiff.mp h1)]
        · have h2 : g' ∉ P := fun h3 => h1 (hiff.mpr h3)
          obtain ⟨b, hb, -⟩ := hg
          obtain ⟨b', hb', -⟩ := hg'
          rw [hb, hb']
          cases b with
          | true => exact absurd (wd_eq_true.mp hb) h1
          | false =>
            cases b' with
            | true => exact absurd (wd_eq_true.mp hb') h2
            | false => rfl)
  refine ⟨V, W, hadj, hint, fun i hi => (hV i hi).2, fun j hj => ?_⟩
  obtain ⟨h1, h2⟩ := hW j hj
  obtain ⟨b, hb, -⟩ := (hG j).mp h1
  cases b with
  | true => exact absurd (wd_eq_true.mp hb) h2
  | false => exact (wd_eq_false hd).mp hb

end SGCrit.Fan
