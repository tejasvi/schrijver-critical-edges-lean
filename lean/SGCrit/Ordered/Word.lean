import SGCrit.SpecL
import SGCrit.Fan.Blocks

/-!
# Blocks of signs, read from the left

A word is a function `w : ℕ → Option Bool` (`true` for `+`, `false` for `-`, `none` for `0`), and `st w t` is the state after
the positions `0, …, t - 1`: the number of blocks of equal signs so far and the current sign (`SGCrit.Fan.Blocks`). Here the
word is described by its first sign `ps` and by the first positions `fe w j` of its blocks `j = 1, 2, …`.

* `more_blocks`: if `w'` extends `w` and has another first sign, then `w'` has more blocks than `w` at every position from the first sign
  of `w` on.
* `vs w k = {fe w 1, fe w 3, …, fe w (2k - 1)}`: the first elements of the blocks `1, 3, …, 2k - 1`, if there are at least `2k - 1`
  blocks; this is the set `v(X)` of Section 10 of version 7 of the note.
* `arrow_vs` (Lemma 10.3 of the note, for these sets): if `w'` extends `w`, the two words have different first signs, and both have
  at least `2k - 1` blocks, then `vs w' k → vs w k`.
-/

namespace SGCrit.Ordered

open SGCrit.Fan (step st st_succ step_same step_new step_fst_le st_mono)

variable {w w' : ℕ → Option Bool}

/-! ### The state and the first sign -/

theorem cnt_mono (w : ℕ → Option Bool) {t t' : ℕ} (h : t ≤ t') : (st w t).1 ≤ (st w t').1 := by
  induction t', h using Nat.le_induction with
  | base => exact le_rfl
  | succ t' _ ih => exact ih.trans (step_fst_le _ _)

theorem cnt_succ_le (w : ℕ → Option Bool) (t : ℕ) : (st w (t + 1)).1 ≤ (st w t).1 + 1 := by
  rw [st_succ]
  cases w t with
  | none => exact Nat.le_succ _
  | some b =>
    by_cases h : 1 ≤ (st w t).1 ∧ (st w t).2 = b
    · rw [step_same h]
      exact Nat.le_succ _
    · rw [step_new h]

/-- The first sign, computed from a state with at least one block: the current sign if the number of blocks is odd, and the other
sign if it is even. -/
def ps (s : ℕ × Bool) : Bool := if s.1 % 2 = 1 then s.2 else !s.2

theorem ps_odd {s : ℕ × Bool} (h : s.1 % 2 = 1) : ps s = s.2 := ite_eq_left h

theorem ps_even {s : ℕ × Bool} (h : ¬ s.1 % 2 = 1) : ps s = !s.2 := ite_eq_right h

theorem ps_step {s : ℕ × Bool} (h : 1 ≤ s.1) (o : Option Bool) : ps (step s o) = ps s := by
  cases o with
  | none => rfl
  | some b =>
    by_cases h1 : 1 ≤ s.1 ∧ s.2 = b
    · rw [step_same h1]
    · rw [step_new h1]
      have h2 : s.2 = !b := by
        have h3 : s.2 ≠ b := fun h4 => h1 ⟨h, h4⟩
        revert h3
        cases s.2 <;> cases b <;> simp
      by_cases h3 : s.1 % 2 = 1
      · rw [ps_odd h3, ps_even (s := (s.1 + 1, b)) (by show ¬ (s.1 + 1) % 2 = 1; omega), h2]
      · rw [ps_even h3, ps_odd (s := (s.1 + 1, b)) (by show (s.1 + 1) % 2 = 1; omega), h2, Bool.not_not]

/-- The first sign does not change after the first block has begun. -/
theorem ps_st {t t' : ℕ} (h : t ≤ t') (h1 : 1 ≤ (st w t).1) : ps (st w t') = ps (st w t) := by
  induction t', h using Nat.le_induction with
  | base => rfl
  | succ t' ht ih =>
    rw [st_succ, ps_step (h1.trans (cnt_mono w ht)), ih]

theorem st_some {t : ℕ} {b : Bool} (h : w t = some b) : 1 ≤ (st w (t + 1)).1 ∧ (st w (t + 1)).2 = b := by
  rw [st_succ, h]
  by_cases h1 : 1 ≤ (st w t).1 ∧ (st w t).2 = b
  · rw [step_same h1]
    exact h1
  · rw [step_new h1]
    exact ⟨Nat.succ_le_succ (Nat.zero_le _), rfl⟩

/-- A sign in an odd block is the first sign. -/
theorem sign_odd {t T : ℕ} (ht : t < T) {b : Bool} (h : w t = some b) (hodd : (st w (t + 1)).1 % 2 = 1) : b = ps (st w T) := by
  have h1 := st_some h
  rw [ps_st (Nat.succ_le_of_lt ht) h1.1, ps_odd hodd, h1.2]

/-- A sign in an even block is not the first sign. -/
theorem sign_even {t T : ℕ} (ht : t < T) {b : Bool} (h : w t = some b) (heven : ¬ (st w (t + 1)).1 % 2 = 1) :
    b = !ps (st w T) := by
  have h1 := st_some h
  rw [ps_st (Nat.succ_le_of_lt ht) h1.1, ps_even heven, h1.2, Bool.not_not]

/-- If `w'` extends `w` and has another first sign, then `w'` has more blocks than `w` at every position from the first sign of `w`
on. -/
theorem more_blocks (h : ∀ t b, w t = some b → w' t = some b) {T : ℕ} (hne : ps (st w T) ≠ ps (st w' T)) {t : ℕ} (ht : t ≤ T)
    (h1 : 1 ≤ (st w t).1) : (st w t).1 + 1 ≤ (st w' t).1 := by
  rcases st_mono h t with h2 | ⟨h2, h3⟩
  · exact h2
  · exfalso
    apply hne
    rw [ps_st ht h1, ps_st ht (h2 ▸ h1)]
    unfold ps
    rw [h2, h3]

/-! ### The first positions of the blocks -/

/-- The first position of the block `j`, if `w` has at least `j` blocks (otherwise the value is `0`). -/
noncomputable def fe (w : ℕ → Option Bool) (j : ℕ) : ℕ := sInf {t | j ≤ (st w (t + 1)).1}

theorem fe_le {j t : ℕ} (h : j ≤ (st w (t + 1)).1) : fe w j ≤ t := Nat.sInf_le h

theorem fe_lt {j T : ℕ} (hj : 1 ≤ j) (h : j ≤ (st w T).1) : fe w j < T := by
  cases T with
  | zero => exact absurd h (by show ¬ j ≤ 0; omega)
  | succ T => exact Nat.lt_succ_of_le (fe_le h)

theorem fe_cnt {j T : ℕ} (hj : 1 ≤ j) (h : j ≤ (st w T).1) : (st w (fe w j + 1)).1 = j := by
  have hne : {t | j ≤ (st w (t + 1)).1}.Nonempty := by
    cases T with
    | zero => exact absurd h (by show ¬ j ≤ 0; omega)
    | succ T => exact ⟨T, h⟩
  have h1 : j ≤ (st w (fe w j + 1)).1 := Nat.sInf_mem hne
  have h2 : (st w (fe w j)).1 < j := by
    by_contra hc
    have hc' : j ≤ (st w (fe w j)).1 := not_lt.mp hc
    exact absurd (fe_lt hj hc') (lt_irrefl _)
  have h3 := cnt_succ_le w (fe w j)
  omega

theorem fe_some {j T : ℕ} (hj : 1 ≤ j) (h : j ≤ (st w T).1) : ∃ b, w (fe w j) = some b := by
  cases hw : w (fe w j) with
  | some b => exact ⟨b, rfl⟩
  | none =>
    exfalso
    have h1 := fe_cnt hj h
    rw [st_succ, hw] at h1
    have h2 : j ≤ (st w (fe w j)).1 := h1.symm.le
    exact absurd (fe_lt hj h2) (lt_irrefl _)

theorem fe_strict {j j' T : ℕ} (hj : 1 ≤ j) (hjj : j < j') (h : j' ≤ (st w T).1) : fe w j < fe w j' := by
  by_contra hc
  have h1 := cnt_mono w (Nat.succ_le_succ (not_lt.mp hc))
  have h2 := fe_cnt hj (hjj.le.trans h)
  have h3 := fe_cnt (hj.trans hjj.le) h
  have h4 : (st w (fe w j' + 1)).1 ≤ (st w (fe w j + 1)).1 := h1
  omega

/-- `fe` depends only on the numbers of blocks. -/
theorem fe_congr (h : ∀ t, (st w t).1 = (st w' t).1) (j : ℕ) : fe w j = fe w' j := by
  unfold fe
  congr 1
  ext t
  show j ≤ (st w (t + 1)).1 ↔ j ≤ (st w' (t + 1)).1
  rw [h]

/-! ### The sets `vs w k` -/

/-- The first elements of the blocks `1, 3, …, 2k - 1`, if `w` has at least `2k - 1` blocks. -/
noncomputable def vs (w : ℕ → Option Bool) (k : ℕ) : Finset ℕ := (Finset.range k).image (fun i => fe w (2 * i + 1))

theorem mem_vs {k t : ℕ} : t ∈ vs w k ↔ ∃ i, i < k ∧ fe w (2 * i + 1) = t := by
  simp [vs]

theorem vs_congr (h : ∀ t, (st w t).1 = (st w' t).1) (k : ℕ) : vs w k = vs w' k := by
  unfold vs
  exact Finset.image_congr (fun i _ => fe_congr h (2 * i + 1))

section Sets

variable {k T : ℕ}

theorem vs_card (h : 2 * k ≤ (st w T).1 + 1) : (vs w k).card = k := by
  unfold vs
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi i' hi' he
  have h1 : i < k := by simpa using hi
  have h2 : i' < k := by simpa using hi'
  have he' : fe w (2 * i + 1) = fe w (2 * i' + 1) := he
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h3 | h3
  · exact absurd (fe_strict (w := w) (T := T) (j := 2 * i + 1) (j' := 2 * i' + 1) (by omega) (by omega) (by omega)) (by omega)
  · exact absurd (fe_strict (w := w) (T := T) (j := 2 * i' + 1) (j' := 2 * i + 1) (by omega) (by omega) (by omega)) (by omega)

/-- The elements of `vs w k` carry the first sign. -/
theorem vs_sign (h : 2 * k ≤ (st w T).1 + 1) {t : ℕ} (ht : t ∈ vs w k) : t < T ∧ w t = some (ps (st w T)) := by
  obtain ⟨i, hi, rfl⟩ := mem_vs.mp ht
  have h1 : 2 * i + 1 ≤ (st w T).1 := by omega
  obtain ⟨b, hb⟩ := fe_some (by omega) h1
  have h2 := fe_lt (w := w) (by omega) h1
  have h3 := fe_cnt (w := w) (by omega) h1
  refine ⟨h2, ?_⟩
  rw [hb, sign_odd h2 hb (by rw [h3]; omega)]

/-- No two elements of `vs w k` are consecutive integers. -/
theorem vs_sep (h : 2 * k ≤ (st w T).1 + 1) {t : ℕ} (ht : t ∈ vs w k) : t + 1 ∉ vs w k := by
  intro ht'
  obtain ⟨i, hi, rfl⟩ := mem_vs.mp ht
  obtain ⟨i', hi', he⟩ := mem_vs.mp ht'
  rcases Nat.lt_or_ge i i' with h1 | h1
  · have h2 := fe_strict (w := w) (T := T) (j := 2 * i + 1) (j' := 2 * i + 2) (by omega) (by omega) (by omega)
    have h3 := fe_strict (w := w) (T := T) (j := 2 * i + 2) (j' := 2 * i' + 1) (by omega) (by omega) (by omega)
    omega
  · rcases Nat.eq_or_lt_of_le h1 with h2 | h2
    · subst h2
      omega
    · have h3 := fe_strict (w := w) (T := T) (j := 2 * i' + 1) (j' := 2 * i + 1) (by omega) (by omega) (by omega)
      omega

end Sets

/-! ### The key lemma -/

section Key

variable {k T : ℕ}

/-- The first element of `vs w' k` lies below all elements of `vs w k`. -/
theorem first_lt (h : ∀ t b, w t = some b → w' t = some b) (hne : ps (st w T) ≠ ps (st w' T)) (h1 : 2 * k ≤ (st w T).1 + 1)
    {a : ℕ} (ha : a ∈ vs w k) : fe w' 1 < a := by
  obtain ⟨i, hi, rfl⟩ := mem_vs.mp ha
  have h2 : 2 * i + 1 ≤ (st w T).1 := by omega
  have h3 := fe_lt (w := w) (by omega) h2
  have h4 := fe_cnt (w := w) (by omega) h2
  have h5 := more_blocks (t := fe w (2 * i + 1) + 1) h hne (Nat.succ_le_of_lt h3) (by rw [h4]; omega)
  rw [h4] at h5
  by_contra hc
  have h6 := cnt_mono w' (Nat.succ_le_succ (not_lt.mp hc))
  have h7 := fe_cnt (w := w') (j := 1) (T := fe w (2 * i + 1) + 1) le_rfl (by omega)
  have h8 : (st w' (fe w (2 * i + 1) + 1)).1 ≤ (st w' (fe w' 1 + 1)).1 := h6
  omega

/-- The last element of `vs w k` lies above all elements of `vs w' k`. -/
theorem lt_last (h : ∀ t b, w t = some b → w' t = some b) (hne : ps (st w T) ≠ ps (st w' T)) (h1 : 2 * k ≤ (st w T).1 + 1)
    (h1' : 2 * k ≤ (st w' T).1 + 1) {b : ℕ} (hb : b ∈ vs w' k) : b < fe w (2 * (k - 1) + 1) := by
  obtain ⟨i, hi, rfl⟩ := mem_vs.mp hb
  have h2 : 2 * (k - 1) + 1 ≤ (st w T).1 := by omega
  have h3 := fe_lt (w := w) (by omega) h2
  have h4 := fe_cnt (w := w) (by omega) h2
  have h5 := more_blocks (t := fe w (2 * (k - 1) + 1) + 1) h hne (Nat.succ_le_of_lt h3) (by rw [h4]; omega)
  rw [h4] at h5
  by_contra hc
  have h6 := cnt_mono w' (Nat.succ_le_succ (not_lt.mp hc))
  have h7 := fe_cnt (w := w') (j := 2 * i + 1) (T := T) (by omega) (by omega)
  have h8 : (st w' (fe w (2 * (k - 1) + 1) + 1)).1 ≤ (st w' (fe w' (2 * i + 1) + 1)).1 := h6
  omega

/-- **The key lemma** (Lemma 10.3 of the note, for the first elements of the blocks): if `w'` extends `w`, the two words have
different first signs, and both have at least `2k - 1` blocks, then `vs w' k → vs w k`. -/
theorem arrow_vs (h : ∀ t b, w t = some b → w' t = some b) (hne : ps (st w T) ≠ ps (st w' T)) (hk : 1 ≤ k)
    (h1 : 2 * k ≤ (st w T).1 + 1) (h1' : 2 * k ≤ (st w' T).1 + 1) : Arrow (vs w' k) (vs w k) := by
  have hdisj : ∀ z, z ∈ vs w' k → z ∉ vs w k := by
    intro z hz' hz
    have h2 := (vs_sign h1' hz').2
    have h3 := h z _ (vs_sign h1 hz).2
    rw [h2] at h3
    exact hne (Option.some.inj h3).symm
  refine ⟨Finset.disjoint_left.mpr hdisj, ⟨fe w' 1, mem_vs.mpr ⟨0, by omega, rfl⟩, fun a ha => first_lt h hne h1 ha⟩, ?_⟩
  intro a ha a' ha' haa hno b hb
  by_contra hc
  -- `b` lies above `a'`
  have hba : a < b := lt_of_le_of_ne (not_lt.mp hc) (fun e => hdisj b hb (e ▸ ha))
  have hba' : a' < b := by
    by_contra hc'
    have h2 : b < a' := lt_of_le_of_ne (not_lt.mp hc') (fun e => hdisj b hb (e.symm ▸ ha'))
    exact hno b (Or.inl hb) ⟨hba, h2⟩
  -- the numbers of blocks of `w'` up to `a`, `x`, `a'` and `b`, where `x = fe w (2 * i + 2)` is the first element of the block of `w`
  -- after the one of `a`
  obtain ⟨haT, hwa⟩ := vs_sign h1 ha
  obtain ⟨haT', hwa'⟩ := vs_sign h1 ha'
  have hbT := (vs_sign h1' hb).1
  obtain ⟨i, hi, hai⟩ := mem_vs.mp ha
  obtain ⟨i', hi', hai'⟩ := mem_vs.mp ha'
  obtain ⟨j, hj, hbj⟩ := mem_vs.mp hb
  have hii : i < i' := by
    by_contra hc2
    rcases Nat.eq_or_lt_of_le (not_lt.mp hc2) with h2 | h2
    · subst h2
      omega
    · have h3 := fe_strict (w := w) (T := T) (j := 2 * i' + 1) (j' := 2 * i + 1) (by omega) (by omega) (by omega)
      omega
  have hx1 : 2 * i + 2 ≤ (st w T).1 := by omega
  obtain ⟨s, hs⟩ := fe_some (w := w) (j := 2 * i + 2) (by omega) hx1
  have hxT := fe_lt (w := w) (j := 2 * i + 2) (by omega) hx1
  have hxc := fe_cnt (w := w) (j := 2 * i + 2) (by omega) hx1
  have hax := fe_strict (w := w) (T := T) (j := 2 * i + 1) (j' := 2 * i + 2) (by omega) (by omega) hx1
  have hxa := fe_strict (w := w) (T := T) (j := 2 * i + 2) (j' := 2 * i' + 1) (by omega) (by omega) (by omega)
  have hsx := sign_even hxT hs (by rw [hxc]; omega)
  rw [hai] at hax
  rw [hai'] at hxa
  -- parity in `w'`
  have hneg : ps (st w T) = !ps (st w' T) := by
    revert hne
    cases ps (st w T) <;> cases ps (st w' T) <;> simp
  have pa : ¬ (st w' (a + 1)).1 % 2 = 1 := by
    intro ho
    exact hne (sign_odd haT (h a _ hwa) ho)
  have pa' : ¬ (st w' (a' + 1)).1 % 2 = 1 := by
    intro ho
    exact hne (sign_odd haT' (h a' _ hwa') ho)
  have px : (st w' (fe w (2 * i + 2) + 1)).1 % 2 = 1 := by
    by_contra he
    have h2 := sign_even hxT (h _ _ hs) he
    rw [hsx] at h2
    exact hne (Bool.not_inj h2)
  have m1 := cnt_mono w' (Nat.succ_le_succ hax.le)
  have m2 := cnt_mono w' (Nat.succ_le_succ hxa.le)
  have m3 := cnt_mono w' (Nat.succ_le_succ hba'.le)
  have m4 := cnt_mono w' (Nat.succ_le_of_lt hbT)
  have hbc := fe_cnt (w := w') (j := 2 * j + 1) (T := T) (by omega) (by omega)
  rw [hbj] at hbc
  -- the first element of the block after the one of `a` lies strictly between `a` and `a'`
  obtain ⟨r, hr⟩ : ∃ r, r = (st w' (a + 1)).1 := ⟨_, rfl⟩
  have m1' : (st w' (a + 1)).1 ≤ (st w' (fe w (2 * i + 2) + 1)).1 := m1
  have m2' : (st w' (fe w (2 * i + 2) + 1)).1 ≤ (st w' (a' + 1)).1 := m2
  have m3' : (st w' (a' + 1)).1 ≤ (st w' (b + 1)).1 := m3
  have m4' : (st w' (b + 1)).1 ≤ (st w' T).1 := m4
  have hrx : r + 1 ≤ (st w' (fe w (2 * i + 2) + 1)).1 := by omega
  have hy1 : fe w' (r + 1) ≤ fe w (2 * i + 2) := fe_le hrx
  have hyc := fe_cnt (w := w') (j := r + 1) (T := T) (by omega) (by omega)
  have hy2 : a < fe w' (r + 1) := by
    by_contra hc2
    have h2 : (st w' (fe w' (r + 1) + 1)).1 ≤ (st w' (a + 1)).1 := cnt_mono w' (Nat.succ_le_succ (not_lt.mp hc2))
    omega
  have hy3 : fe w' (r + 1) ∈ vs w' k := mem_vs.mpr ⟨r / 2, by omega, by rw [show 2 * (r / 2) + 1 = r + 1 by omega]⟩
  exact hno _ (Or.inl hy3) ⟨hy2, lt_of_le_of_lt hy1 hxa⟩

end Key

end SGCrit.Ordered
