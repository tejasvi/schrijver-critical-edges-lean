import SGCrit.Shape.Star
import SGCrit.SmallReg

/-!
# From finitely many good words to all levels

`coverAll cs as c` checks that every word of the list `as` lies above a rotated or reversed word of the lists in `cs` (`belowB`,
`orient`); the number `c` contains, for every word of `as`, a digit in base `65536` that says which one. If the words in `cs` are good, so
are those of `as` (`good_of_coverAll`). `wordsSum d s` and `wordsSmall d s` list all words with `d` entries and sum `s`, respectively
those with entries at most `2`.

`good_levels`: for fixed `d`, if all words with sum `2K` are good and all words with a larger even sum and entries at most `2` are good,
then all words with even sum at least `2K` are good (contraction of an entry `≥ 3`). Words with `d` entries at most `2` have sum at most
`2d`; if the sum is `2d`, the edge has a regular end, and Theorem 1.1 applies (`good_top`). -/

namespace SGCrit.Shape

/-! ### Comparing words -/

/-- `Below b a` as a Boolean test. -/
def belowB : List ℕ → List ℕ → Bool
  | [], [] => true
  | y :: b, x :: a => Nat.ble y x && Nat.beq ((x - y) % 2) 0 && (!(Nat.beq y 0) || Nat.beq x 0) && belowB b a
  | [], _ :: _ => false
  | _ :: _, [] => false

theorem below_of_belowB : ∀ {b a : List ℕ}, belowB b a = true → Below b a
  | [], [], _ => List.Forall₂.nil
  | y :: b, x :: a, h => by
    rw [belowB, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have e1 := Nat.le_of_ble_eq_true h1
    have e2 := Nat.eq_of_beq_eq_true h2
    refine List.Forall₂.cons ⟨(x - y) / 2, by omega, fun hy => ?_⟩ (below_of_belowB h4)
    rw [hy] at h3
    have h5 : Nat.beq x 0 = true := by
      revert h3
      cases Nat.beq x 0 <;> decide
    rw [Nat.eq_of_beq_eq_true h5, Nat.zero_sub]
  | [], _ :: _, h => absurd h Bool.false_ne_true
  | _ :: _, [], h => absurd h Bool.false_ne_true

/-- The word `c`, reversed if `f`, and rotated by `r`. -/
def orient (c : List ℕ) (r : ℕ) (f : Bool) : List ℕ := (if f = true then c.reverse else c).rotate r

theorem good_orient {m : ℕ} {c : List ℕ} (h : Good m c) (r : ℕ) (f : Bool) : Good m (orient c r f) := by
  unfold orient
  apply good_rotate'
  cases f with
  | false =>
    rw [ite_eq_right Bool.false_ne_true]
    exact h
  | true =>
    rw [ite_eq_left rfl]
    apply good_reverse
    rw [List.reverse_reverse]
    exact h

/-- The entry `i` of a list. -/
def nth {α : Type} : List α → ℕ → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: l, i + 1 => nth l i

theorem mem_of_nth {α : Type} : ∀ {l : List α} {i : ℕ} {x : α}, nth l i = some x → x ∈ l
  | [], _, _, h => by cases h
  | y :: l, 0, x, h => by
    have h1 : y = x := Option.some.inj h
    rw [h1]
    exact List.mem_cons_self
  | _ :: l, _ + 1, _, h => List.mem_cons_of_mem _ (mem_of_nth (l := l) h)

/-- The word `a` lies above the word that the digit `w` names: `w = 2048 j + 32 i + 16 f + r` (`i < 64`, `f < 2`, `r < 16`) stands for the
entry `i` of the list `j` in `cs`, reversed if `f = 1`, and rotated by `r`. -/
def coverOne (cs : List (List (List ℕ))) (w : ℕ) (a : List ℕ) : Bool :=
  match nth cs (w / 2048) with
  | some l =>
    match nth l (w / 32 % 64) with
    | some c => belowB (orient c (w % 16) (Nat.beq (w / 16 % 2) 1)) a
    | none => false
  | none => false

/-- Every word of the list lies above the word in `cs` that its digit names. -/
def coverAll (cs : List (List (List ℕ))) : List (List ℕ) → ℕ → Bool
  | [], _ => true
  | a :: as, c => coverOne cs (c % 65536) a && coverAll cs as (c / 65536)

theorem good_of_coverOne {m : ℕ} {cs : List (List (List ℕ))} (hcs : ∀ l ∈ cs, ∀ c ∈ l, Good m c) {w : ℕ} {a : List ℕ}
    (h : coverOne cs w a = true) : Good m a := by
  unfold coverOne at h
  cases hl : nth cs (w / 2048) with
  | none =>
    rw [hl] at h
    exact absurd h Bool.false_ne_true
  | some l =>
    rw [hl] at h
    cases hc : nth l (w / 32 % 64) with
    | none =>
      simp only [hc] at h
      exact absurd h Bool.false_ne_true
    | some c =>
      simp only [hc] at h
      exact good_of_below (below_of_belowB h) (good_orient (hcs l (mem_of_nth hl) c (mem_of_nth hc)) _ _)

theorem good_of_coverAll {m : ℕ} {cs : List (List (List ℕ))} (hcs : ∀ l ∈ cs, ∀ c ∈ l, Good m c) :
    ∀ {as : List (List ℕ)} {c : ℕ}, coverAll cs as c = true → ∀ a ∈ as, Good m a
  | [], _, _, a, ha => absurd ha List.not_mem_nil
  | b :: as, c, h, a, ha => by
    rw [coverAll, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with h1 | h1
    · rw [h1]
      exact good_of_coverOne hcs h.1
    · exact good_of_coverAll hcs h.2 a h1

/-! ### Lists of words -/

/-- The words with `d` entries and sum `s`. -/
def wordsSum : ℕ → ℕ → List (List ℕ)
  | 0, s => if s = 0 then [[]] else []
  | d + 1, s => (List.range (s + 1)).flatMap (fun x => (wordsSum d (s - x)).map (fun a => x :: a))

theorem mem_wordsSum : ∀ {d s : ℕ} {a : List ℕ}, a.length = d → a.sum = s → a ∈ wordsSum d s
  | 0, s, a, hd, hs => by
    have ha := List.eq_nil_of_length_eq_zero hd
    rw [ha, List.sum_nil] at hs
    rw [ha, wordsSum, ite_eq_left hs.symm]
    exact List.mem_singleton_self _
  | d + 1, s, a, hd, hs => by
    cases a with
    | nil => cases hd
    | cons x a =>
      rw [List.length_cons] at hd
      rw [List.sum_cons] at hs
      rw [wordsSum, List.mem_flatMap]
      exact ⟨x, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨a, mem_wordsSum (by omega) (by omega), rfl⟩⟩

/-- The words with `d` entries at most `2` and sum `s`. -/
def wordsSmall : ℕ → ℕ → List (List ℕ)
  | 0, s => if s = 0 then [[]] else []
  | d + 1, s => [0, 1, 2].flatMap (fun x => if x ≤ s then (wordsSmall d (s - x)).map (fun a => x :: a) else [])

theorem mem_wordsSmall : ∀ {d s : ℕ} {a : List ℕ}, a.length = d → a.sum = s → (∀ x ∈ a, x ≤ 2) → a ∈ wordsSmall d s
  | 0, s, a, hd, hs, _ => by
    have ha := List.eq_nil_of_length_eq_zero hd
    rw [ha, List.sum_nil] at hs
    rw [ha, wordsSmall, ite_eq_left hs.symm]
    exact List.mem_singleton_self _
  | d + 1, s, a, hd, hs, h2 => by
    cases a with
    | nil => cases hd
    | cons x a =>
      rw [List.length_cons] at hd
      rw [List.sum_cons] at hs
      have hx := h2 x List.mem_cons_self
      have hx' : x ∈ [0, 1, 2] := by
        have h3 : x = 0 ∨ x = 1 ∨ x = 2 := by omega
        rcases h3 with h3 | h3 | h3 <;> rw [h3] <;> decide
      rw [wordsSmall, List.mem_flatMap]
      refine ⟨x, hx', ?_⟩
      rw [ite_eq_left (show x ≤ s by omega)]
      exact List.mem_map.mpr ⟨a, mem_wordsSmall (by omega) (by omega) (fun y hy => h2 y (List.mem_cons_of_mem _ hy)), rfl⟩

/-! ### All levels -/

/-- The level form of the contraction lemma for words (the colouring form of Corollary 7.3 of the note). -/
theorem good_levels {d m K : ℕ} (hbase : ∀ a : List ℕ, a.length = d → a.sum = 2 * K → Good m a)
    (hsmall : ∀ k, K < k → ∀ a : List ℕ, a.length = d → a.sum = 2 * k → (∀ x ∈ a, x ≤ 2) → Good m a) :
    ∀ k, K ≤ k → ∀ a : List ℕ, a.length = d → a.sum = 2 * k → Good m a := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact hbase
  | succ k hk ih =>
    intro a hl hs
    by_cases h2 : ∀ x ∈ a, x ≤ 2
    · exact hsmall (k + 1) (by omega) a hl hs h2
    · obtain ⟨x, hx, hx3⟩ : ∃ x ∈ a, 3 ≤ x := by
        by_contra hcon
        exact h2 fun x hx => by
          by_contra h3
          exact hcon ⟨x, hx, by omega⟩
      obtain ⟨p, q, rfl⟩ := List.append_of_mem hx
      obtain ⟨y, rfl⟩ : ∃ y, x = y + 3 := ⟨x - 3, by omega⟩
      apply good_contract_at
      apply ih
      · rw [← hl, List.length_append, List.length_append, List.length_cons, List.length_cons]
      · rw [List.sum_append, List.sum_cons] at hs ⊢
        omega

/-- In a word with entries at most `2` there are no three consecutive positions in `V ∪ W`. -/
theorem bit_three {a : List ℕ} (h : ∀ x ∈ a, x ≤ 2) (i : ℕ) :
    ¬ (bit a i = true ∧ bit a (i + 1) = true ∧ bit a (i + 2) = true) := by
  induction a generalizing i with
  | nil => exact fun h1 => Bool.false_ne_true h1.1
  | cons x a ih =>
    have hx := h x List.mem_cons_self
    rintro ⟨h0, h1, h2⟩
    rcases Nat.lt_or_ge x i with h3 | h3
    · obtain ⟨j, rfl⟩ : ∃ j, i = x + 1 + j := ⟨i - x - 1, by omega⟩
      rw [bit_gt] at h0
      rw [show x + 1 + j + 1 = x + 1 + (j + 1) by omega, bit_gt] at h1
      rw [show x + 1 + j + 2 = x + 1 + (j + 2) by omega, bit_gt] at h2
      exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) j ⟨h0, h1, h2⟩
    · have h4 : x = i ∨ x = i + 1 ∨ x = i + 2 := by omega
      have h5 := bit_eq x a
      rcases h4 with h4 | h4 | h4
      · rw [← h4, h5] at h0
        exact Bool.false_ne_true h0
      · rw [← h4, h5] at h1
        exact Bool.false_ne_true h1
      · rw [← h4, h5] at h2
        exact Bool.false_ne_true h2

theorem not_hasThree_of_word {n k : ℕ} {V W : SGVert n k} {a : List ℕ} (hn : n = len a) (h2 : ∀ x ∈ a, x ≤ 2)
    (hb : ∀ i : Fin n, (i ∈ V.1 ∨ i ∈ W.1) ↔ bit a i.val = true) : ¬ HasThree V.1 W.1 := by
  rintro ⟨x, h0, h1, h3⟩
  have hx := x.isLt
  have ha : a ≠ [] := by
    rintro rfl
    rw [len_nil] at hn
    omega
  have hl := bit_last ha
  rw [hb] at h0 h1 h3
  rw [cycSucc_val'] at h1 h3
  rw [cycSucc_val'] at h3
  by_cases c1 : x.val + 1 < n
  · rw [ite_eq_left c1] at h1 h3
    by_cases c2 : x.val + 1 + 1 < n
    · rw [ite_eq_left c2] at h3
      exact bit_three h2 x.val ⟨h0, h1, h3⟩
    · rw [show x.val + 1 = len a - 1 by omega, hl] at h1
      exact Bool.false_ne_true h1
  · rw [show x.val = len a - 1 by omega, hl] at h0
    exact Bool.false_ne_true h0

/-- A word with `d` entries at most `2` and sum `2d`: the edge has a regular end, so Theorem 1.1 applies. -/
theorem good_top {d : ℕ} (hd : 1 ≤ d) {a : List ℕ} (hl : a.length = d) (hs : a.sum = 2 * d) (h2 : ∀ x ∈ a, x ≤ 2) :
    Good (d + 1) a := by
  intro n k hn hk V W hadj hil hb
  have hla : len a = a.sum + a.length := rfl
  have hkd : k = d := by omega
  have hreg := isRegular_of_noThree_eq V W hadj.2 hil (not_hasThree_of_word hn h2 hb) (by omega) (by omega)
  have h1 := colouring n k V W hreg hadj
  rwa [show n - 2 * k + 1 = d + 1 by omega] at h1

/-- A word with `d` entries at most `2` has sum at most `2d`. -/
theorem sum_le_of_small {d : ℕ} {a : List ℕ} (hl : a.length = d) (h2 : ∀ x ∈ a, x ≤ 2) : a.sum ≤ 2 * d := by
  have h1 := List.sum_le_length_nsmul a 2 h2
  rw [hl, smul_eq_mul] at h1
  omega

end SGCrit.Shape
