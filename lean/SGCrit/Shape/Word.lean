import SGCrit.CorL
import Mathlib.Data.List.Rotate
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Interlacing edges as words

Let `VW` be an interlacing edge of `SG(n,k)` and `d = n - 2k ≥ 1`. After a rotation of `C_n` the last position `n - 1` does not lie in
`V ∪ W`. Then `V ∪ W` is described by the word `a = (a_1, …, a_d)` of natural numbers with sum `2k`: read from the position `0`, there
are `a_1` positions in `V ∪ W`, one position outside, `a_2` positions in `V ∪ W`, one position outside, and so on. The positive entries
are the sizes of the components of `C_n[V ∪ W]`; an entry `0` stands inside a run of positions outside `V ∪ W`. This is the shape `(s; r)`
of Section 7 of the note, written as one sequence: every component size `s_i` is followed by `r_i - 1` zeros.

`Good m a` says that `SG(n,k) - VW` has a proper colouring with `m` colours for every interlacing edge `VW` with the word `a`. It does not
change if the word is rotated (`good_rotate`, `good_comm`) or reversed (`good_reverse`), and by the contraction lemma (Lemma 7.1 of the
note, `lemmaC`) `Good m b` gives `Good m a` if `a` arises from `b` by adding even numbers to positive entries (`good_of_below`).
`word_of_edge`: every interlacing edge has a word, after a rotation. `colorable_of_good`: if all words with `d` entries and sum `2k` are
good, then `SG(2k+d,k) - VW` has a proper colouring with `m` colours for every interlacing edge `VW`.
-/

namespace SGCrit.Shape

variable {n k : ℕ}

/-! ### The positions of a word -/

/-- The length of the cycle that belongs to the word `a`: every entry `x` stands for `x + 1` positions. -/
def len (a : List ℕ) : ℕ := a.sum + a.length

/-- The position `i` belongs to `V ∪ W`, for the word `a`. -/
def bit : List ℕ → ℕ → Bool
  | [], _ => false
  | x :: a, i => if i < x then true else if i = x then false else bit a (i - x - 1)

theorem len_nil : len [] = 0 := rfl

theorem len_cons (x : ℕ) (a : List ℕ) : len (x :: a) = x + 1 + len a := by
  unfold len
  rw [List.sum_cons, List.length_cons]
  omega

theorem len_append (a b : List ℕ) : len (a ++ b) = len a + len b := by
  unfold len
  rw [List.sum_append, List.length_append]
  omega

theorem sum_reverse' (a : List ℕ) : a.reverse.sum = a.sum := (List.reverse_perm a).sum_eq

theorem len_reverse (a : List ℕ) : len a.reverse = len a := by
  unfold len
  rw [sum_reverse', List.length_reverse]

theorem bit_lt {x i : ℕ} {a : List ℕ} (h : i < x) : bit (x :: a) i = true := by
  rw [bit, ite_eq_left h]

theorem bit_eq (x : ℕ) (a : List ℕ) : bit (x :: a) x = false := by
  rw [bit, ite_eq_right (Nat.lt_irrefl x), ite_eq_left rfl]

theorem bit_gt (x : ℕ) (a : List ℕ) (i : ℕ) : bit (x :: a) (x + 1 + i) = bit a i := by
  rw [bit, ite_eq_right (by omega), ite_eq_right (by omega), show x + 1 + i - x - 1 = i by omega]

theorem bit_append (a b : List ℕ) (i : ℕ) : bit (a ++ b) i = if i < len a then bit a i else bit b (i - len a) := by
  induction a generalizing i with
  | nil => rw [List.nil_append, len_nil, ite_eq_right (Nat.not_lt_zero i), Nat.sub_zero]
  | cons x a ih =>
    rw [List.cons_append, len_cons]
    rcases Nat.lt_trichotomy i x with h | h | h
    · rw [bit_lt h, ite_eq_left (by omega), bit_lt h]
    · rw [h, bit_eq, ite_eq_left (by omega), bit_eq]
    · obtain ⟨j, rfl⟩ : ∃ j, i = x + 1 + j := ⟨i - x - 1, by omega⟩
      rw [bit_gt, ih]
      by_cases hj : j < len a
      · rw [ite_eq_left hj, ite_eq_left (by omega), bit_gt]
      · rw [ite_eq_right hj, ite_eq_right (by omega), show x + 1 + j - (x + 1 + len a) = j - len a by omega]

/-- The last position does not belong to `V ∪ W`. -/
theorem bit_last {a : List ℕ} (h : a ≠ []) : bit a (len a - 1) = false := by
  induction a with
  | nil => exact absurd rfl h
  | cons x a ih =>
    rw [len_cons]
    by_cases ha : a = []
    · subst ha
      rw [len_nil, show x + 1 + 0 - 1 = x by omega, bit_eq]
    · have h1 : 1 ≤ len a := by
        have h2 : 1 ≤ a.length := List.length_pos_of_ne_nil ha
        unfold len
        omega
      rw [show x + 1 + len a - 1 = x + 1 + (len a - 1) by omega, bit_gt]
      exact ih ha

theorem bit_shift1 (x : ℕ) (a : List ℕ) (j : ℕ) : bit ((x + 1) :: a) (j + 1) = bit (x :: a) j := by
  rcases Nat.lt_trichotomy j x with h | h | h
  · rw [bit_lt h, bit_lt (by omega)]
  · rw [h, bit_eq, bit_eq]
  · obtain ⟨i, rfl⟩ : ∃ i, j = x + 1 + i := ⟨j - x - 1, by omega⟩
    rw [bit_gt, show x + 1 + i + 1 = (x + 1) + 1 + i by omega, bit_gt]

/-- The reversed word, read from the end. -/
theorem bit_reverse (a : List ℕ) (i : ℕ) (h : i + 2 ≤ len a) : bit a.reverse (len a - 2 - i) = bit a i := by
  induction a generalizing i with
  | nil =>
    rw [len_nil] at h
    omega
  | cons x a ih =>
    rw [len_cons] at h
    rw [List.reverse_cons, bit_append, len_reverse, len_cons]
    rcases Nat.lt_trichotomy i x with h1 | h1 | h1
    · rw [ite_eq_right (by omega), bit_lt h1, bit_lt (by omega)]
    · have hne : a ≠ [] := by
        rintro rfl
        rw [len_nil] at h
        omega
      have h2 := bit_last (a := a.reverse) (by simpa using hne)
      rw [len_reverse] at h2
      rw [h1, bit_eq, ite_eq_left (by omega), show x + 1 + len a - 2 - x = len a - 1 by omega]
      exact h2
    · obtain ⟨j, rfl⟩ : ∃ j, i = x + 1 + j := ⟨i - x - 1, by omega⟩
      rw [bit_gt, ite_eq_left (by omega), show x + 1 + len a - 2 - (x + 1 + j) = len a - 2 - j by omega]
      exact ih j (by omega)

/-! ### Good words and rotations -/

/-- `SG(n,k) - VW` has a proper colouring with `m` colours for every interlacing edge `VW` with the word `a` (`n = len a`, `2k` is the sum
of `a`). For a word with an odd sum there is no such edge, and the condition is empty. -/
def Good (m : ℕ) (a : List ℕ) : Prop :=
  ∀ n k : ℕ, n = len a → 2 * k = a.sum → ∀ V W : SGVert n k, (SG n k).Adj V W → Interlacing V.1 W.1 →
    (∀ i : Fin n, (i ∈ V.1 ∨ i ∈ W.1) ↔ bit a i.val = true) → ((SG n k).deleteEdges {s(V, W)}).Colorable m

theorem good_rot1 {m x : ℕ} {a : List ℕ} (h : Good m (a ++ [x])) : Good m (x :: a) := by
  intro n k hn hk V W hadj hil hb
  rw [len_cons] at hn
  rw [List.sum_cons] at hk
  obtain ⟨r, hr⟩ : ∃ r, r = len a := ⟨_, rfl⟩
  apply colorable_of_rot r
  refine h n k ?_ ?_ (rotV r V) (rotV r W) (rotV_adj r hadj) (hil.rotSet r) ?_
  · rw [len_append, len_cons, len_nil]
    omega
  · rw [List.sum_append, List.sum_cons, List.sum_nil]
    omega
  · intro j
    have hj := j.isLt
    show (j ∈ rotSet r V.1 ∨ j ∈ rotSet r W.1) ↔ _
    rw [mem_rotSet_iff (by omega), mem_rotSet_iff (by omega), hb, bit_append]
    have hv : (rot (n - r) j).val = if j.val < len a then x + 1 + j.val else j.val - len a := by
      show (j.val + (n - r)) % n = _
      rw [show n - r = x + 1 by omega]
      by_cases h1 : j.val < len a
      · rw [ite_eq_left h1, Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [ite_eq_right h1, show j.val + (x + 1) = (j.val - len a) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hv]
    by_cases h1 : j.val < len a
    · rw [ite_eq_left h1, ite_eq_left h1, bit_gt]
    · rw [ite_eq_right h1, ite_eq_right h1]
      rcases Nat.lt_or_ge (j.val - len a) x with h2 | h2
      · rw [bit_lt h2, bit_lt h2]
      · rw [show j.val - len a = x by omega, bit_eq, bit_eq]

/-- A word is good if a rotated word is. -/
theorem good_rotate {m : ℕ} (i : ℕ) {a : List ℕ} (h : Good m (a.rotate i)) : Good m a := by
  induction i generalizing a with
  | zero => rwa [List.rotate_zero] at h
  | succ i ih =>
    cases a with
    | nil => rwa [List.rotate_nil] at h
    | cons x a =>
      rw [List.rotate_cons_succ] at h
      exact good_rot1 (ih h)

theorem good_comm {m : ℕ} {a b : List ℕ} (h : Good m (b ++ a)) : Good m (a ++ b) := by
  apply good_rotate a.length
  rwa [List.rotate_append_length_eq]

/-- A rotated word is good if the word is. -/
theorem good_rotate' {m : ℕ} (i : ℕ) {a : List ℕ} (h : Good m a) : Good m (a.rotate i) := by
  by_cases ha : a = []
  · rwa [ha, List.rotate_nil, ← ha]
  · have h1 : 1 ≤ a.length := List.length_pos_of_ne_nil ha
    apply good_rotate (a.length * i - i)
    have h2 : i ≤ a.length * i := Nat.le_mul_of_pos_left i h1
    rw [List.rotate_rotate, Nat.add_sub_cancel' h2, List.rotate_length_mul]
    exact h

/-! ### Reflections -/

/-- The reflection `i ↦ n - 2 - i` of `C_n`; it fixes the position `n - 1`. -/
def refl (i : Fin n) : Fin n := ⟨(2 * n - 2 - i.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem refl_val (i : Fin n) : (refl i).val = if i.val + 2 ≤ n then n - 2 - i.val else n - 1 := by
  have hi := i.isLt
  show (2 * n - 2 - i.val) % n = _
  by_cases h : i.val + 2 ≤ n
  · rw [ite_eq_left h, show 2 * n - 2 - i.val = (n - 2 - i.val) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [ite_eq_right h, show 2 * n - 2 - i.val = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]

theorem refl_refl (i : Fin n) : refl (refl i) = i := by
  apply Fin.ext
  have hi := i.isLt
  rw [refl_val, refl_val]
  split_ifs <;> omega

theorem refl_injective : Function.Injective (refl : Fin n → Fin n) := fun a b h => by
  rw [← refl_refl a, h, refl_refl]

/-- The image of a set under `refl`. -/
def reflSet (S : Finset (Fin n)) : Finset (Fin n) := S.map ⟨refl, refl_injective⟩

theorem mem_reflSet {S : Finset (Fin n)} {x : Fin n} : x ∈ reflSet S ↔ refl x ∈ S := by
  unfold reflSet
  rw [Finset.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    show refl (refl y) ∈ S
    rwa [refl_refl]
  · intro h
    exact ⟨refl x, h, refl_refl x⟩

theorem cycSucc_refl (i : Fin n) : cycSucc (refl (cycSucc i)) = refl i := by
  apply Fin.ext
  have hi := i.isLt
  rw [cycSucc_val', refl_val, refl_val, cycSucc_val']
  split_ifs <;> omega

theorem cycIndep_reflSet {S : Finset (Fin n)} (h : CycIndep S) : CycIndep (reflSet S) := by
  intro i hi hi'
  rw [mem_reflSet] at hi hi'
  exact h _ hi' (by rw [cycSucc_refl]; exact hi)

/-- The reflection of a vertex of `SG(n,k)`. -/
def reflV (U : SGVert n k) : SGVert n k :=
  ⟨reflSet U.1, (Finset.card_map _).trans U.2.1, cycIndep_reflSet U.2.2⟩

theorem reflV_injective : Function.Injective (reflV : SGVert n k → SGVert n k) := fun _ _ h =>
  Subtype.ext (Finset.map_injective _ (congrArg Subtype.val h))

theorem reflV_adj {U U' : SGVert n k} (h : (SG n k).Adj U U') : (SG n k).Adj (reflV U) (reflV U') :=
  ⟨fun e => h.1 (reflV_injective e), (Finset.disjoint_map _).mpr h.2⟩

/-- A colouring of `SG(n,k)` without the reflected edge pulls back to `SG(n,k) - VW`. -/
theorem colorable_of_refl {V W : SGVert n k} {m : ℕ}
    (h : ((SG n k).deleteEdges {s(reflV V, reflV W)}).Colorable m) : ((SG n k).deleteEdges {s(V, W)}).Colorable m := by
  obtain ⟨C⟩ := h
  refine ⟨SimpleGraph.Coloring.mk (fun U => C (reflV U)) ?_⟩
  intro U U' hUU'
  rw [SimpleGraph.deleteEdges_adj] at hUU'
  obtain ⟨hadj, hnot⟩ := hUU'
  apply C.valid
  rw [SimpleGraph.deleteEdges_adj]
  refine ⟨reflV_adj hadj, ?_⟩
  intro hmem
  apply hnot
  rw [Set.mem_singleton_iff] at hmem ⊢
  rcases Sym2.eq_iff.mp hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [reflV_injective h1, reflV_injective h2]
  · rw [reflV_injective h1, reflV_injective h2, Sym2.eq_swap]

theorem fwd_refl (x y : Fin n) : fwd (refl x) (refl y) = fwd y x := by
  have hx := x.isLt
  have hy := y.isLt
  rw [fwd_eq, fwd_eq, refl_val, refl_val]
  split_ifs <;> omega

theorem fwd_rest {p y q : Fin n} (h1 : 0 < fwd p y) (h2 : fwd p y < fwd p q) : 0 < fwd y q ∧ fwd y q < fwd p q := by
  have hp := p.isLt
  have hy := y.isLt
  have hq := q.isLt
  simp only [fwd_eq] at h1 h2 ⊢
  split_ifs at h1 h2 ⊢ <;> omega

theorem half_refl {X Y : Finset (Fin n)}
    (h : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → ∃ y ∈ Y, 0 < fwd x y ∧ fwd x y < fwd x x') :
    ∀ x ∈ reflSet X, ∀ x' ∈ reflSet X, x ≠ x' → ∃ y ∈ reflSet Y, 0 < fwd x y ∧ fwd x y < fwd x x' := by
  intro x hx x' hx' hne
  rw [mem_reflSet] at hx hx'
  obtain ⟨y, hy, h1, h2⟩ := h (refl x') hx' (refl x) hx (fun e => hne (refl_injective e).symm)
  refine ⟨refl y, mem_reflSet.mpr (by rwa [refl_refl]), ?_⟩
  have e1 : fwd x (refl y) = fwd y (refl x) := by
    have e := fwd_refl (refl x) y
    rwa [refl_refl] at e
  have e2 : fwd x x' = fwd (refl x') (refl x) := (fwd_refl x' x).symm
  rw [e1, e2]
  exact fwd_rest h1 h2

/-- Reflections preserve interlacing. -/
theorem interlacing_refl {V W : Finset (Fin n)} (h : Interlacing V W) : Interlacing (reflSet V) (reflSet W) :=
  ⟨half_refl h.1, half_refl h.2⟩

/-- A word is good if the reversed word is. -/
theorem good_reverse {m : ℕ} {a : List ℕ} (h : Good m a.reverse) : Good m a := by
  intro n k hn hk V W hadj hil hb
  apply colorable_of_refl
  refine h n k (by rw [len_reverse]; exact hn) (by rw [sum_reverse']; exact hk) (reflV V) (reflV W) (reflV_adj hadj)
    (interlacing_refl hil) ?_
  intro j
  have hj := j.isLt
  show (j ∈ reflSet V.1 ∨ j ∈ reflSet W.1) ↔ _
  rw [mem_reflSet, mem_reflSet, hb, refl_val]
  by_cases h1 : j.val + 2 ≤ n
  · have e := bit_reverse a (n - 2 - j.val) (by omega)
    rw [ite_eq_left h1, ← e, show len a - 2 - (n - 2 - j.val) = j.val by omega]
  · have ha : a ≠ [] := by
      rintro rfl
      rw [len_nil] at hn
      omega
    have e := bit_last (a := a.reverse) (by simpa using ha)
    rw [len_reverse] at e
    rw [ite_eq_right h1, show j.val = len a - 1 by omega, e, hn, bit_last ha]

/-! ### Contractions -/

/-- The contraction lemma for the first block. -/
theorem good_contract {m x : ℕ} {a : List ℕ} (h : Good m ((x + 1) :: a)) : Good m ((x + 3) :: a) := by
  intro n k hn hk V W hadj hil hb
  rw [len_cons] at hn
  rw [List.sum_cons] at hk
  have hla : len a = a.sum + a.length := rfl
  have h0 : 0 < n := by omega
  obtain ⟨p, hp⟩ : ∃ p : Fin n, p.val = 0 := ⟨⟨0, h0⟩, rfl⟩
  have e1 : (cycSucc p).val = 1 := by
    rw [cycSucc_val', hp, ite_eq_left (by omega)]
  have e2 : (cycSucc (cycSucc p)).val = 2 := by
    rw [cycSucc_val', e1, ite_eq_left (by omega)]
  have key : ∀ V W : SGVert n k, (SG n k).Adj V W → Interlacing V.1 W.1 →
      (∀ i : Fin n, (i ∈ V.1 ∨ i ∈ W.1) ↔ bit ((x + 3) :: a) i.val = true) → p ∈ V.1 → cycSucc p ∈ W.1 →
      cycSucc (cycSucc p) ∈ V.1 → ((SG n k).deleteEdges {s(V, W)}).Colorable m := by
    intro V W hadj hil hb a0 a1 a2
    obtain ⟨V', W', _, hV', hW', hadj', -, -, hcol⟩ := lemmaC n k V W p (by omega) (by omega) hadj a0 a1 a2
    apply hcol
    refine h (n - 2) (k - 1) (by rw [len_cons]; omega) (by rw [List.sum_cons]; omega) V' W' hadj'
      (by rw [hV', hW']; exact interlacing_pre hadj.2 hil a0 a1 a2 (by omega)) ?_
    intro i
    have hi := i.isLt
    have e : (relab p i).val = i.val + 2 := by
      rw [relab_val', hp]
      split_ifs <;> omega
    rw [hV', hW', mem_pre, mem_pre, hb, e, bit_shift1 (x + 2) a (i.val + 1), bit_shift1 (x + 1) a i.val]
  have T0 : p ∈ V.1 ∨ p ∈ W.1 := (hb p).mpr (by rw [hp]; exact bit_lt (by omega))
  have T1 : cycSucc p ∈ V.1 ∨ cycSucc p ∈ W.1 := (hb _).mpr (by rw [e1]; exact bit_lt (by omega))
  have T2 : cycSucc (cycSucc p) ∈ V.1 ∨ cycSucc (cycSucc p) ∈ W.1 := (hb _).mpr (by rw [e2]; exact bit_lt (by omega))
  rcases three_cases V.2.2 W.2.2 T0 T1 T2 with ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩
  · exact key V W hadj hil hb a0 a1 a2
  · have h1 := key W V hadj.symm ⟨hil.2, hil.1⟩ (fun i => or_comm.trans (hb i)) a0 a1 a2
    rwa [Sym2.eq_swap] at h1

theorem good_contract_at {m x : ℕ} (p : List ℕ) {a : List ℕ} (h : Good m (p ++ (x + 1) :: a)) :
    Good m (p ++ (x + 3) :: a) :=
  good_comm (good_contract (a := a ++ p) (good_comm h))

theorem good_add_at {m x : ℕ} (p : List ℕ) {a : List ℕ} (e : ℕ) (h : Good m (p ++ (x + 1) :: a)) :
    Good m (p ++ (x + 1 + 2 * e) :: a) := by
  induction e with
  | zero => exact h
  | succ e ih =>
    rw [show x + 1 + 2 * e = x + 2 * e + 1 by omega] at ih
    have h1 := good_contract_at p ih
    rwa [show x + 2 * e + 3 = x + 1 + 2 * (e + 1) by omega] at h1

/-- `Below b a`: the word `a` arises from `b` by adding even numbers to positive entries. -/
def Below (b a : List ℕ) : Prop := List.Forall₂ (fun y x => ∃ e, x = y + 2 * e ∧ (y = 0 → e = 0)) b a

theorem good_of_below_aux {m : ℕ} {b a : List ℕ} (h : Below b a) : ∀ p : List ℕ, Good m (p ++ b) → Good m (p ++ a) := by
  induction h with
  | nil => exact fun _ hp => hp
  | @cons y x b a hyx _ ih =>
    intro p hp
    obtain ⟨e, rfl, he⟩ := hyx
    have h1 : Good m (p ++ (y + 2 * e) :: b) := by
      rcases Nat.eq_zero_or_pos y with hy | hy
      · rw [he hy]
        exact hp
      · obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
        exact good_add_at p e hp
    have h2 := ih (p ++ [y + 2 * e]) (by rw [List.append_assoc]; exact h1)
    rw [List.append_assoc] at h2
    exact h2

/-- The contraction lemma for words (the colouring form of Corollary 7.2 of the note). -/
theorem good_of_below {m : ℕ} {b a : List ℕ} (h : Below b a) (hb : Good m b) : Good m a :=
  good_of_below_aux h [] hb

/-! ### Every interlacing edge has a word -/

theorem exists_word (n : ℕ) (f : ℕ → Bool) (hf : f n = false) :
    ∃ a : List ℕ, len a = n + 1 ∧ (∀ i, i < n + 1 → bit a i = f i) ∧
      a.sum = ((Finset.range (n + 1)).filter (fun i => f i = true)).card := by
  induction n generalizing f with
  | zero =>
    refine ⟨[0], rfl, ?_, ?_⟩
    · intro i hi
      have h1 : i = 0 := by omega
      rw [h1, bit_eq, hf]
    · rw [Finset.filter_eq_empty_iff.mpr]
      · rfl
      · intro i hi
        have h1 : i = 0 := by
          have h2 := Finset.mem_range.mp hi
          omega
        rw [h1, hf]
        exact Bool.false_ne_true
  | succ n ih =>
    obtain ⟨a, h1, h2, h3⟩ := ih (fun i => f (i + 1)) hf
    have hc : ((Finset.range (n + 1 + 1)).filter (fun i => f i = true)).card =
        ((Finset.range (n + 1)).filter (fun i => f (i + 1) = true)).card + (if f 0 = true then 1 else 0) := by
      rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
    cases h0 : f 0 with
    | false =>
      refine ⟨0 :: a, by rw [len_cons, h1]; omega, ?_, ?_⟩
      · intro i hi
        rcases Nat.eq_zero_or_pos i with hp | hp
        · rw [hp, bit_eq, h0]
        · obtain ⟨j, rfl⟩ : ∃ j, i = 0 + 1 + j := ⟨i - 1, by omega⟩
          rw [bit_gt, h2 j (by omega)]
          exact congrArg f (by omega)
      · rw [hc, h0, List.sum_cons, h3, ite_eq_right Bool.false_ne_true]
        omega
    | true =>
      cases a with
      | nil =>
        rw [len_nil] at h1
        omega
      | cons x a =>
        refine ⟨(x + 1) :: a, ?_, ?_, ?_⟩
        · rw [len_cons] at h1 ⊢
          omega
        · intro i hi
          rcases Nat.eq_zero_or_pos i with hp | hp
          · rw [hp, bit_lt (by omega), h0]
          · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
            rw [bit_shift1]
            exact h2 j (by omega)
        · rw [List.sum_cons] at h3
          rw [hc, h0, List.sum_cons, ← h3, ite_eq_left rfl]
          omega

/-- Every pair of disjoint vertices of `SG(n,k)`, `d = n - 2k ≥ 1`, has a word with `d` entries and sum `2k`, after a rotation. -/
theorem word_of_edge {d : ℕ} (hd : 1 ≤ d) (hn : n = 2 * k + d) (V W : SGVert n k) (hdisj : Disjoint V.1 W.1) :
    ∃ (r : ℕ) (a : List ℕ), a.length = d ∧ a.sum = 2 * k ∧ len a = n ∧
      ∀ i : Fin n, (i ∈ (rotV r V).1 ∨ i ∈ (rotV r W).1) ↔ bit a i.val = true := by
  classical
  have hcard : (V.1 ∪ W.1).card = 2 * k := by
    rw [Finset.card_union_of_disjoint hdisj, V.2.1, W.2.1]
    omega
  -- a position outside `V ∪ W`, moved to the end
  obtain ⟨c, hc⟩ : ∃ c : Fin n, c ∉ V.1 ∪ W.1 := by
    by_contra hcon
    have h1 : V.1 ∪ W.1 = Finset.univ := Finset.eq_univ_iff_forall.mpr (fun c => by
      by_contra h2
      exact hcon ⟨c, h2⟩)
    rw [h1, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have hcn := c.isLt
  rw [Finset.mem_union] at hc
  obtain ⟨r, hr⟩ : ∃ r, r = n - 1 - c.val := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ → Bool, ∀ i : Fin n, f i.val = decide (i ∈ rotSet r V.1 ∨ i ∈ rotSet r W.1) :=
    ⟨fun j => if hj : j < n then decide ((⟨j, hj⟩ : Fin n) ∈ rotSet r V.1 ∨ (⟨j, hj⟩ : Fin n) ∈ rotSet r W.1) else false,
      fun i => dite_eq_left i.isLt⟩
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hlast : f n' = false := by
    have e : (⟨n', Nat.lt_succ_self n'⟩ : Fin (n' + 1)) = rot r c := by
      apply Fin.ext
      show n' = (c.val + r) % (n' + 1)
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    refine (hf ⟨n', Nat.lt_succ_self n'⟩).trans (decide_eq_false ?_)
    rw [e, rot_mem_rotSet, rot_mem_rotSet]
    exact hc
  obtain ⟨a, h1, h2, h3⟩ := exists_word n' f hlast
  have hsum : a.sum = 2 * k := by
    have e : (Finset.range (n' + 1)).filter (fun i => f i = true) = (rotSet r V.1 ∪ rotSet r W.1).map Fin.valEmbedding := by
      ext j
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_map]
      constructor
      · rintro ⟨hj, hfj⟩
        refine ⟨⟨j, hj⟩, ?_, rfl⟩
        rw [Finset.mem_union]
        have h4 := hf ⟨j, hj⟩
        exact of_decide_eq_true (h4.symm.trans hfj)
      · rintro ⟨i, hi, rfl⟩
        refine ⟨i.isLt, ?_⟩
        show f i.val = true
        rw [hf i]
        exact decide_eq_true (Finset.mem_union.mp hi)
    rw [h3, e, Finset.card_map, Finset.card_union_of_disjoint (disjoint_rotSet.mpr hdisj), card_rotSet, card_rotSet, V.2.1, W.2.1]
    omega
  have hlen : a.length = d := by
    have h4 : len a = a.sum + a.length := rfl
    omega
  refine ⟨r, a, hlen, hsum, h1, fun i => ?_⟩
  rw [h2 i.val i.isLt, hf i]
  exact decide_eq_true_iff.symm

/-- If all words with `d ≥ 1` entries and sum `2k` are good, then `SG(2k+d,k) - VW` has a proper colouring with `m` colours for every
interlacing edge `VW`. -/
theorem colorable_of_good {d k m : ℕ} (hd : 1 ≤ d) (h : ∀ a : List ℕ, a.length = d → a.sum = 2 * k → Good m a) :
    ∀ n, n = 2 * k + d → ∀ V W : SGVert n k, (SG n k).Adj V W → Interlacing V.1 W.1 →
      ((SG n k).deleteEdges {s(V, W)}).Colorable m := by
  intro n hn V W hadj hil
  obtain ⟨r, a, h1, h2, h3, h4⟩ := word_of_edge hd hn V W hadj.2
  apply colorable_of_rot r
  exact h a h1 h2 n k h3.symm h2.symm (rotV r V) (rotV r W) (rotV_adj r hadj) (hil.rotSet r) h4

/-- A word with `d` entries and sum greater than `d(t - 1)` has an entry of size at least `t`. -/
theorem exists_long {a : List ℕ} {d t : ℕ} (hl : a.length = d) (h : d * (t - 1) < a.sum) : ∃ x ∈ a, t ≤ x := by
  by_contra hcon
  have h1 : ∀ x ∈ a, x ≤ t - 1 := fun x hx => by
    by_contra h2
    exact hcon ⟨x, hx, by omega⟩
  have h2 := List.sum_le_length_nsmul a (t - 1) h1
  rw [hl, smul_eq_mul] at h2
  omega

end SGCrit.Shape
