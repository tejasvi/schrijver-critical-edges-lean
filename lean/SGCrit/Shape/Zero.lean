import SGCrit.SpecM
import SGCrit.Shape.Cover

/-!
# Words with an entry `0`

An entry `0` of the word of an interlacing edge `VW` stands for two consecutive positions outside `V ∪ W`. If all entries are positive, no
two such positions are consecutive (`isolated_of_word`). So if the words with `d` entries, sum `2k` and an entry `0` are good, then
`SG(2k+d,k) - VW` has a colouring for every interlacing edge `VW` for which two positions outside `V ∪ W` are consecutive
(`colorable_of_good_zero`). After a rotation the entry `0` is the first one (`good_of_zero`).

`good_step`: the words with sum `s + 2` are good if those with entries at most `2` and those with positive entries are good, and if the
words with sum `s` and an entry `0` are good, because the contraction lemma does not change the entries `0`. -/

namespace SGCrit.Shape

variable {n k : ℕ}

/-! ### Words with positive entries -/

/-- In a word with positive entries, a position outside `V ∪ W` that is not the last one is followed by a position in `V ∪ W`. -/
theorem bit_succ : ∀ {a : List ℕ}, 0 ∉ a → ∀ i, i + 1 < len a → bit a i = false → bit a (i + 1) = true
  | [], _, i, h, _ => by
    rw [len_nil] at h
    omega
  | x :: a, h0, i, h, hi => by
    have ha : 0 ∉ a := fun h1 => h0 (List.mem_cons_of_mem _ h1)
    rw [len_cons] at h
    rcases Nat.lt_trichotomy i x with h1 | h1 | h1
    · rw [bit_lt h1] at hi
      exact absurd hi Bool.true_eq_false.mp
    · subst h1
      cases a with
      | nil =>
        rw [len_nil] at h
        omega
      | cons y a =>
        have hy : 0 < y := Nat.pos_of_ne_zero fun h2 => ha (by rw [h2]; exact List.mem_cons_self)
        exact (bit_gt i (y :: a) 0).trans (bit_lt hy)
    · obtain ⟨j, rfl⟩ : ∃ j, i = x + 1 + j := ⟨i - x - 1, by omega⟩
      rw [bit_gt] at hi
      rw [show x + 1 + j + 1 = x + 1 + (j + 1) by omega, bit_gt]
      exact bit_succ ha j (by omega) hi

/-- If the word of `VW` has only positive entries, then no two positions outside `V ∪ W` are cyclically consecutive. -/
theorem isolated_of_word {V W : SGVert n k} {a : List ℕ} (h0 : 0 ∉ a) (hn : n = len a)
    (hb : ∀ i : Fin n, (i ∈ V.1 ∨ i ∈ W.1) ↔ bit a i.val = true) : IsolatedD V.1 W.1 := by
  intro c hc
  have hcn := c.isLt
  have hc1 : bit a c.val = false := by
    rw [← Bool.not_eq_true, ← hb c]
    exact fun h => hc (Finset.mem_union.mpr h)
  rw [Finset.mem_union, hb (cycSucc c), cycSucc_val']
  by_cases h1 : c.val + 1 < n
  · rw [ite_eq_left h1]
    exact bit_succ h0 c.val (by omega) hc1
  · rw [ite_eq_right h1]
    cases a with
    | nil =>
      rw [len_nil] at hn
      omega
    | cons y a =>
      exact bit_lt (Nat.pos_of_ne_zero fun h2 => h0 (by rw [h2]; exact List.mem_cons_self))

theorem isolated_of_rot (r : ℕ) {V W : SGVert n k} (h : IsolatedD (rotV r V).1 (rotV r W).1) : IsolatedD V.1 W.1 := by
  intro c hc
  have h1 : rot r c ∉ (rotV r V).1 ∪ (rotV r W).1 := fun h2 =>
    hc (Finset.mem_union.mpr ((Finset.mem_union.mp h2).imp rot_mem_rotSet.mp rot_mem_rotSet.mp))
  have h2 := h _ h1
  rw [← rot_cycSucc] at h2
  exact Finset.mem_union.mpr ((Finset.mem_union.mp h2).imp rot_mem_rotSet.mp rot_mem_rotSet.mp)

/-- If all words with `d ≥ 1` entries, sum `2k` and an entry `0` are good, then `SG(2k+d,k) - VW` has a proper colouring with `m` colours
for every interlacing edge `VW` such that some two positions outside `V ∪ W` are cyclically consecutive. -/
theorem colorable_of_good_zero {d m : ℕ} (hd : 1 ≤ d) (h : ∀ a : List ℕ, a.length = d → a.sum = 2 * k → 0 ∈ a → Good m a)
    (hn : n = 2 * k + d) (V W : SGVert n k) (hadj : (SG n k).Adj V W) (hil : Interlacing V.1 W.1) (hD : ¬ IsolatedD V.1 W.1) :
    ((SG n k).deleteEdges {s(V, W)}).Colorable m := by
  obtain ⟨r, a, h1, h2, h3, h4⟩ := word_of_edge hd hn V W hadj.2
  by_cases h0 : 0 ∈ a
  · apply colorable_of_rot r
    exact h a h1 h2 h0 n k h3.symm h2.symm (rotV r V) (rotV r W) (rotV_adj r hadj) (hil.rotSet r) h4
  · exact absurd (isolated_of_rot r (isolated_of_word h0 h3.symm h4)) hD

/-! ### Lists of words -/

theorem good_of_zero {d m s : ℕ} (h : ∀ a : List ℕ, a.length = d → a.sum = s → Good m (0 :: a)) {a : List ℕ}
    (hl : a.length = d + 1) (hs : a.sum = s) (h0 : 0 ∈ a) : Good m a := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem h0
  apply good_comm
  refine h (q ++ p) ?_ ?_
  · rw [List.length_append, List.length_cons] at hl
    rw [List.length_append]
    omega
  · rw [List.sum_append, List.sum_cons] at hs
    rw [List.sum_append]
    omega

theorem map_pred_succ : ∀ {a : List ℕ}, 0 ∉ a → (a.map (fun x => x - 1)).map (fun x => x + 1) = a
  | [], _ => rfl
  | x :: a, h => by
    have hx : x ≠ 0 := fun h1 => h (by rw [h1]; exact List.mem_cons_self)
    rw [List.map_cons, List.map_cons, map_pred_succ fun h1 => h (List.mem_cons_of_mem _ h1), Nat.sub_add_cancel (by omega)]

theorem sum_map_pred : ∀ {a : List ℕ}, 0 ∉ a → (a.map (fun x => x - 1)).sum + a.length = a.sum
  | [], _ => rfl
  | x :: a, h => by
    have hx : x ≠ 0 := fun h1 => h (by rw [h1]; exact List.mem_cons_self)
    have h2 := sum_map_pred fun h1 => h (List.mem_cons_of_mem _ h1)
    rw [List.map_cons, List.sum_cons, List.sum_cons, List.length_cons]
    omega

/-- Every word with `d` positive entries and sum `s + d` arises from a word with sum `s` by adding `1` to every entry. -/
theorem mem_wordsPos {d s : ℕ} {a : List ℕ} (hl : a.length = d) (hs : a.sum = s + d) (h0 : 0 ∉ a) :
    a ∈ (wordsSum d s).map (List.map (fun x => x + 1)) := by
  have h1 := sum_map_pred h0
  exact List.mem_map.mpr ⟨a.map (fun x => x - 1), mem_wordsSum ((List.length_map _).trans hl) (by omega), map_pred_succ h0⟩

/-! ### From the words with an entry `0` to the next level -/

theorem good_step {d m s : ℕ} (hz : ∀ a : List ℕ, a.length = d → a.sum = s → 0 ∈ a → Good m a)
    (hsmall : ∀ a : List ℕ, a.length = d → a.sum = s + 2 → (∀ x ∈ a, x ≤ 2) → Good m a)
    (hpos : ∀ a : List ℕ, a.length = d → a.sum = s + 2 → 0 ∉ a → Good m a) :
    ∀ a : List ℕ, a.length = d → a.sum = s + 2 → Good m a := by
  intro a hl hs
  by_cases h0 : 0 ∈ a
  · by_cases h2 : ∀ x ∈ a, x ≤ 2
    · exact hsmall a hl hs h2
    · obtain ⟨x, hx, hx3⟩ : ∃ x ∈ a, 3 ≤ x := by
        by_contra hcon
        exact h2 fun x hx => by
          by_contra h3
          exact hcon ⟨x, hx, by omega⟩
      obtain ⟨p, q, rfl⟩ := List.append_of_mem hx
      obtain ⟨y, rfl⟩ : ∃ y, x = y + 3 := ⟨x - 3, by omega⟩
      apply good_contract_at
      apply hz
      · rw [← hl, List.length_append, List.length_append, List.length_cons, List.length_cons]
      · rw [List.sum_append, List.sum_cons] at hs ⊢
        omega
      · rcases List.mem_append.mp h0 with h | h
        · exact List.mem_append_left _ h
        · rcases List.mem_cons.mp h with h | h
          · omega
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  · exact hpos a hl hs h0

end SGCrit.Shape
