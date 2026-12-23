import SGCrit.Five

/-!
# Arcs inside `V ∪ W`: alternation and exact counts (tools for Section 6 of the note)

* `succ_mem_V_iff`: of two consecutive positions in `V ∪ W`, exactly one lies in `V`.
* `type_arc`: along an arc of positions in `V ∪ W`, membership in `V` alternates.
* `card_odd_arc`: on an arc of odd length inside `V ∪ W`, the end whose elements include the first position of the
  arc has one more element than the other (`σ(P) = ±1`).
* `Interlacing.alt_run01`: for an interlacing edge with `0, 1 ∉ V ∪ W`, the positions `n - 1` and `2` lie one in `V`
  and one in `W`.
-/

namespace SGCrit

variable {n k : ℕ}

/-- Of two consecutive positions in `V ∪ W`, exactly one lies in `V`. -/
theorem succ_mem_V_iff {V W : SGVert n k} {x : Fin n} (hx : x ∈ V.1 ∪ W.1) (hx' : cycSucc x ∈ V.1 ∪ W.1) :
    (cycSucc x ∈ V.1 ↔ x ∉ V.1) := by
  constructor
  · intro h hxV
    exact V.2.2 x hxV h
  · intro hxV
    have hxW : x ∈ W.1 := by
      rcases Finset.mem_union.mp hx with h | h
      · exact absurd h hxV
      · exact h
    rcases Finset.mem_union.mp hx' with h | h
    · exact h
    · exact absurd h (W.2.2 x hxW)

/-- Along an arc `lo < x < hi` of positions in `V ∪ W` with first position `f`, a position `x` lies in `V` exactly
when `f` does, if `x - f` is even, and exactly when `f` does not, if `x - f` is odd. -/
theorem type_arc {V W : SGVert n k} {lo hi : ℕ} (hin : ∀ x : Fin n, lo < x.val → x.val < hi → x ∈ V.1 ∪ W.1)
    (f : Fin n) (hf : f.val = lo + 1) :
    ∀ x : Fin n, lo < x.val → x.val < hi → ((x ∈ V.1 ↔ f ∈ V.1) ↔ (x.val - lo - 1) % 2 = 0) := by
  have key : ∀ j : ℕ, ∀ x : Fin n, x.val = lo + 1 + j → x.val < hi →
      ((x ∈ V.1 ↔ f ∈ V.1) ↔ j % 2 = 0) := by
    intro j
    induction j with
    | zero =>
      intro x hx _
      rw [show x = f from Fin.ext (by omega)]
      simp
    | succ j ih =>
      intro x hx hxhi
      have hy : lo + 1 + j < n := by omega
      have hyx : cycSucc (⟨lo + 1 + j, hy⟩ : Fin n) = x := by
        apply Fin.ext
        rw [cycSucc_val_of_lt (by show lo + 1 + j + 1 < n; omega)]
        show lo + 1 + j + 1 = x.val
        omega
      have hyin : (⟨lo + 1 + j, hy⟩ : Fin n) ∈ V.1 ∪ W.1 :=
        hin _ (by show lo < lo + 1 + j; omega) (by show lo + 1 + j < hi; omega)
      have hxin : cycSucc (⟨lo + 1 + j, hy⟩ : Fin n) ∈ V.1 ∪ W.1 := by
        rw [hyx]
        exact hin x (by omega) hxhi
      have e := succ_mem_V_iff hyin hxin
      rw [hyx] at e
      have ih' := ih ⟨lo + 1 + j, hy⟩ rfl (by show lo + 1 + j < hi; omega)
      have hpar : (j + 1) % 2 = 0 ↔ ¬ (j % 2 = 0) := by omega
      rw [e, hpar, ← ih']
      tauto
  intro x h1 h2
  exact key (x.val - lo - 1) x (by omega) h2

/-- On an arc `lo < x < hi` of odd length inside `V ∪ W` with first position `f`, the end containing `f` has one
more element in the arc than the other end. -/
theorem card_odd_arc {V W : SGVert n k} (hd : Disjoint V.1 W.1) {lo hi : ℕ} (hhi : hi ≤ n)
    (hodd : (hi - lo - 1) % 2 = 1) (hin : ∀ x : Fin n, lo < x.val → x.val < hi → x ∈ V.1 ∪ W.1)
    (f : Fin n) (hf : f.val = lo + 1) :
    (f ∈ V.1 → (V.1.filter (· ∈ arcSet lo hi)).card = (W.1.filter (· ∈ arcSet lo hi)).card + 1) ∧
    (f ∉ V.1 → (W.1.filter (· ∈ arcSet lo hi)).card = (V.1.filter (· ∈ arcSet lo hi)).card + 1) := by
  obtain ⟨l, hlv⟩ : ∃ l : Fin n, l.val = hi - 1 := ⟨⟨hi - 1, by omega⟩, rfl⟩
  have hlA : lo < l.val ∧ l.val < hi := by omega
  have hl_in : l ∈ V.1 ∪ W.1 := hin l hlA.1 hlA.2
  have htype : l ∈ V.1 ↔ f ∈ V.1 := (type_arc hin f hf l hlA.1 hlA.2).mpr (by omega)
  have hin' : ∀ x : Fin n, lo < x.val → x.val < hi - 1 → x ∈ V.1 ∪ W.1 := fun x h1 h2 => hin x h1 (by omega)
  have hc := card_even_arc (V := V) (W := W) (by omega : hi - 1 ≤ n) (by omega : (hi - 1 - lo - 1) % 2 = 0) hin'
  have split : ∀ S : Finset (Fin n), (S.filter (· ∈ arcSet lo hi)).card =
      (S.filter (· ∈ arcSet lo (hi - 1))).card + (if l ∈ S then 1 else 0) := by
    intro S
    have h1 : ((S.filter (· ∈ arcSet lo hi)).filter (fun x => x = l)).card +
        ((S.filter (· ∈ arcSet lo hi)).filter (fun x => ¬ x = l)).card = (S.filter (· ∈ arcSet lo hi)).card :=
      Finset.card_filter_add_card_filter_not _
    have h2 : (S.filter (· ∈ arcSet lo hi)).filter (fun x => ¬ x = l) = S.filter (· ∈ arcSet lo (hi - 1)) := by
      ext x
      simp only [Finset.mem_filter, mem_arcSet]
      constructor
      · rintro ⟨⟨hxS, hx1, hx2⟩, hxl⟩
        have hne : x.val ≠ hi - 1 := fun h => hxl (Fin.ext (h.trans hlv.symm))
        exact ⟨hxS, hx1, by omega⟩
      · rintro ⟨hxS, hx1, hx2⟩
        refine ⟨⟨hxS, hx1, by omega⟩, fun h => ?_⟩
        rw [h] at hx2
        omega
    have h3 : (S.filter (· ∈ arcSet lo hi)).filter (fun x => x = l) = if l ∈ S then {l} else ∅ := by
      rw [Finset.filter_eq']
      by_cases hlS : l ∈ S
      · rw [ite_eq_left (Finset.mem_filter.mpr ⟨hlS, mem_arcSet.mpr hlA⟩), ite_eq_left hlS]
      · rw [ite_eq_right (fun h => hlS (Finset.mem_filter.mp h).1), ite_eq_right hlS]
    rw [← h1, h2, h3]
    split_ifs <;> simp [Nat.add_comm]
  rw [split V.1, split W.1]
  constructor
  · intro hfV
    have hlV : l ∈ V.1 := htype.mpr hfV
    have hlW : l ∉ W.1 := fun h => Finset.disjoint_left.mp hd hlV h
    rw [ite_eq_left hlV, ite_eq_right hlW]
    omega
  · intro hfV
    have hlV : l ∉ V.1 := fun h => hfV (htype.mp h)
    have hlW : l ∈ W.1 := by
      rcases Finset.mem_union.mp hl_in with h | h
      · exact absurd h hlV
      · exact h
    rw [ite_eq_right hlV, ite_eq_left hlW]
    omega

/-- For an interlacing edge with `0, 1 ∉ V ∪ W`, the positions `n - 1` and `2` (the neighbours of the run `{0, 1}`)
lie one in `V` and one in `W`. -/
theorem Interlacing.alt_run01 {V W : Finset (Fin n)} (h : Interlacing V W) (hn : 4 ≤ n) {p q : Fin n}
    (hp : p.val = n - 1) (hq : q.val = 2) (h0 : ∀ x : Fin n, x.val = 0 → x ∉ V ∪ W)
    (h1 : ∀ x : Fin n, x.val = 1 → x ∉ V ∪ W) (hqVW : q ∈ V ∪ W) :
    (p ∈ V → q ∈ W) ∧ (p ∈ W → q ∈ V) := by
  refine h.alt hqVW (fun e => by rw [e] at hp; omega) ?_
  intro t ht1 ht2
  simp only [fwd_eq] at ht1 ht2
  have htn := t.isLt
  have ht : t.val = 0 ∨ t.val = 1 := by
    split_ifs at ht1 ht2 <;> omega
  rcases ht with ht | ht
  · exact h0 t ht
  · exact h1 t ht

end SGCrit
