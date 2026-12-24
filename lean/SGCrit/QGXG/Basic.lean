import Mathlib.Order.Interval.Finset.Nat

/-!
# Section 9 of the note (version 5): pairs, control systems and almost-interlacing pairs

Section 9 of version 5 of the note (*Critical edges of Schrijver graphs*) proves that the graphs `QG(n,k)` of Kaiser
and Stehlík equal the graphs `XG(n,k)` of almost-interlacing pairs (Theorem 1.5). This file sets up the combinatorics
of Section 9 and proves Lemmas 9.1–9.3.

Conventions. As in Section 9 of the note, and unlike the rest of this library (which uses `Fin n`), the cycle `C_n`
has vertex set `[n] = {1, …, n}`, here natural numbers, with `n` and `1` consecutive. The elements `c_i < d_i` of a
control pair satisfy `c_i ≤ k - 1 < k + 1 ≤ d_i`, so the interval `[d_i, c_i]` of `C_n` is `[d_i, n] ∪ [1, c_i]`
(`inDC`). Two elements of a set `S` are consecutive (`Gap S x y`: `y` follows `x`) when no element of `S` lies
between them, walking forward from `x` to `y`; the gap through `n` and `1` goes from `max S` to `min S`.

* `IsV n k A`, `IsPair n k A B`: vertices and pairs.
* `CS n k A B P`: `P = [(c_1, d_1), …, (c_t, d_t)]` is a control system for `(A, B)` (conditions (C1)–(C4)).
* `SwIn P A z`: after switching along `P`, the element `z` of `S = A ∪ B` lies in the first set (it changes sets
  exactly when it lies in an odd number of the intervals `[d_i, c_i]`); `AltOK A B P`: switching gives an
  interlacing pair (any two consecutive elements of `S` lie in different sets).
* `Alternator n k A B P`, and `AlmostInter n k A B`: `(A, B)` is almost-interlacing, an edge of `XG(n,k)`.
* Lemma 9.1 (`parity`), Lemma 9.2 (`profile`) and Lemma 9.3 (`L1`).
-/

namespace SGCrit.QGXG

/-- `A` is a vertex of `SG(n,k)` in the numbering `1, …, n`: a `k`-subset of `[n]` with no two cyclically
consecutive elements. -/
def IsV (n k : ℕ) (A : Finset ℕ) : Prop :=
  (∀ x ∈ A, 1 ≤ x ∧ x ≤ n) ∧ A.card = k ∧ (∀ x ∈ A, x + 1 ∉ A) ∧ ¬ (n ∈ A ∧ 1 ∈ A)

/-- A pair `(A, B)`: disjoint vertices of `SG(n,k)`. -/
def IsPair (n k : ℕ) (A B : Finset ℕ) : Prop := IsV n k A ∧ IsV n k B ∧ Disjoint A B

/-- `y` follows `x` in `S`: `x ≠ y` are consecutive elements of `S`. Either `x < y` and no element of `S` lies
strictly between them, or `y < x` with `y = min S` and `x = max S` (the gap through `n` and `1`). -/
def Gap (S : Finset ℕ) (x y : ℕ) : Prop :=
  x ∈ S ∧ y ∈ S ∧ ((x < y ∧ ∀ s ∈ S, ¬ (x < s ∧ s < y)) ∨ (y < x ∧ ∀ s ∈ S, y ≤ s ∧ s ≤ x))

/-- `z` lies in the open gap `(x, y)`, walking forward from `x` to `y` (through `n` and `1` when `y < x`; only
elements of `[n]` are considered). -/
def inGap (x y z : ℕ) : Prop := (x < y ∧ x < z ∧ z < y) ∨ (y < x ∧ (x < z ∨ z < y))

instance (x y z : ℕ) : Decidable (inGap x y z) := by unfold inGap; infer_instance

/-- `z` lies in the interval `[d, c] = [d, n] ∪ [1, c]` of a control pair `(c, d)`, `c < d` (for `z ∈ [n]`). -/
def inDC (c d z : ℕ) : Prop := d ≤ z ∨ z ≤ c

instance (c d z : ℕ) : Decidable (inDC c d z) := by unfold inDC; infer_instance

/-- The number of intervals `[d_i, c_i]` of `P` that contain `z`. -/
def cnt (P : List (ℕ × ℕ)) (z : ℕ) : ℕ := P.countP (fun p => decide (inDC p.1 p.2 z))

/-- The number of the elements `c_1, …, c_t, d_1, …, d_t` of `P` in the gap `(x, y)`; for a control system these
elements are distinct, so this is `|X(P) ∩ (x, y)|`. -/
def xcnt (P : List (ℕ × ℕ)) (x y : ℕ) : ℕ :=
  P.countP (fun p => decide (inGap x y p.1)) + P.countP (fun p => decide (inGap x y p.2))

/-- After switching along `P`, the element `z` lies in the first set: `z` changes sets exactly when it lies in an
odd number of the intervals `[d_i, c_i]`. -/
def SwIn (P : List (ℕ × ℕ)) (A : Finset ℕ) (z : ℕ) : Prop := (z ∈ A ↔ cnt P z % 2 = 0)

/-- `P = [(c_1, d_1), …, (c_t, d_t)]` is a control system for `(A, B)` in `C_n` (conditions (C1)–(C4) of
Section 9). -/
structure CS (n k : ℕ) (A B : Finset ℕ) (P : List (ℕ × ℕ)) : Prop where
  /-- (C1): `c_1 < ⋯ < c_t`. -/
  c_lt : (P.map Prod.fst).Pairwise (· < ·)
  /-- (C2): `d_1 > ⋯ > d_t`. -/
  d_gt : (P.map Prod.snd).Pairwise (· > ·)
  /-- (C1): `1 ≤ c_i ≤ k - 1`. -/
  c_mem : ∀ p ∈ P, 1 ≤ p.1 ∧ p.1 + 1 ≤ k
  /-- (C2): `k + 1 ≤ d_i ≤ n`. -/
  d_mem : ∀ p ∈ P, k + 1 ≤ p.2 ∧ p.2 ≤ n
  /-- (C3): `c_i, d_i ∉ A ∪ B`. -/
  notin : ∀ p ∈ P, p.1 ∉ A ∧ p.1 ∉ B ∧ p.2 ∉ A ∧ p.2 ∉ B
  /-- (C4): `|[d_i, c_i] ∩ A| = c_i`. -/
  cntA : ∀ p ∈ P, (A.filter (fun z => inDC p.1 p.2 z)).card = p.1
  /-- (C4): `|[d_i, c_i] ∩ B| = c_i`. -/
  cntB : ∀ p ∈ P, (B.filter (fun z => inDC p.1 p.2 z)).card = p.1

/-- Switching `(A, B)` along `P` gives an interlacing pair: any two consecutive elements of `S = A ∪ B` lie in
different sets. -/
def AltOK (A B : Finset ℕ) (P : List (ℕ × ℕ)) : Prop :=
  ∀ x y, Gap (A ∪ B) x y → (SwIn P A x ↔ ¬ SwIn P A y)

/-- `P` is an alternator of `(A, B)` in `C_n`: a control system along which switching gives an interlacing pair. -/
def Alternator (n k : ℕ) (A B : Finset ℕ) (P : List (ℕ × ℕ)) : Prop := CS n k A B P ∧ AltOK A B P

/-- `(A, B)` is almost-interlacing in `C_n`, an edge of `XG(n,k)`: a pair with an alternator. -/
def AlmostInter (n k : ℕ) (A B : Finset ℕ) : Prop := IsPair n k A B ∧ ∃ P, Alternator n k A B P

/-- For a control pair `(c, d)`, `c < d`, and `x ≠ y` outside `{c, d}`: exactly one of `x`, `y` lies in `[d, c]` if
and only if `|{c, d} ∩ (x, y)|` is odd. -/
theorem pair_par {c d x y : ℕ} (hcd : c < d) (hxc : x ≠ c) (hxd : x ≠ d) (hyc : y ≠ c)
    (hyd : y ≠ d) :
    ((if inDC c d x then 1 else 0) + (if inDC c d y then 1 else 0) + (if inGap x y c then 1 else 0) +
      (if inGap x y d then 1 else 0)) % 2 = 0 := by
  unfold inDC inGap
  split_ifs <;> omega

theorem sum_par (P : List (ℕ × ℕ)) {x y : ℕ}
    (hP : ∀ p ∈ P, p.1 < p.2 ∧ x ≠ p.1 ∧ x ≠ p.2 ∧ y ≠ p.1 ∧ y ≠ p.2) :
    (cnt P x + cnt P y + xcnt P x y) % 2 = 0 := by
  induction P with
  | nil => simp [cnt, xcnt]
  | cons p P ih =>
    obtain ⟨hcd, hxc, hxd, hyc, hyd⟩ := hP p (List.mem_cons.mpr (Or.inl rfl))
    have ih' := ih (fun q hq => hP q (List.mem_cons.mpr (Or.inr hq)))
    have h := pair_par hcd hxc hxd hyc hyd
    simp only [cnt, xcnt, List.countP_cons, decide_eq_true_eq] at ih' ⊢
    split_ifs at h ⊢ <;> omega

theorem gap_equiv {a b : Prop} [Decidable a] [Decidable b] {u v w : ℕ} (h : (u + v + w) % 2 = 0) :
    ((a ↔ u % 2 = 0) ↔ ¬ (b ↔ v % 2 = 0)) ↔ (w % 2 = 1 ↔ (a ↔ b)) := by
  have hw : w % 2 = (u % 2 + v % 2) % 2 := by omega
  rcases Nat.mod_two_eq_zero_or_one u with hu | hu <;> rcases Nat.mod_two_eq_zero_or_one v with hv | hv <;>
    rw [hw, hu, hv] <;> by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]

/-- **Lemma 9.1.** A control system `P` for `(A, B)` is an alternator if and only if for every gap `(x, y)` of `S`
the number of elements of `X(P)` in `(x, y)` is odd exactly when `x` and `y` lie in the same one of `A`, `B`. -/
theorem parity {n k : ℕ} {A B : Finset ℕ} {P : List (ℕ × ℕ)} (hcs : CS n k A B P) :
    AltOK A B P ↔ ∀ x y, Gap (A ∪ B) x y → (xcnt P x y % 2 = 1 ↔ (x ∈ A ↔ y ∈ A)) := by
  unfold AltOK SwIn
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  apply imp_congr_right
  intro hg
  apply gap_equiv
  obtain ⟨hx, hy, -⟩ := hg
  apply sum_par
  intro p hpP
  obtain ⟨n1, n2, n3, n4⟩ := hcs.notin p hpP
  have hc := hcs.c_mem p hpP
  have hd := hcs.d_mem p hpP
  have hxS := Finset.mem_union.mp hx
  have hyS := Finset.mem_union.mp hy
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    rcases hxS with h | h
    · exact n1 h
    · exact n2 h
  · rintro rfl
    rcases hxS with h | h
    · exact n3 h
    · exact n4 h
  · rintro rfl
    rcases hyS with h | h
    · exact n1 h
    · exact n2 h
  · rintro rfl
    rcases hyS with h | h
    · exact n3 h
    · exact n4 h

/-- **Lemma 9.2.** Let `(c, d)` be a pair of a control system for `(A, B)`. Then `[d, n]` meets both `A` and `B`, and
if `[d, n] ∩ S` consists of one element of `A` and one element of `B`, then `c = 1`. -/
theorem profile {n k : ℕ} {A B : Finset ℕ} {P : List (ℕ × ℕ)} (hp : IsPair n k A B) (hcs : CS n k A B P)
    {p : ℕ × ℕ} (hpP : p ∈ P) :
    (∃ a ∈ A, p.2 ≤ a) ∧ (∃ b ∈ B, p.2 ≤ b) ∧
      ((A.filter (fun z => p.2 ≤ z)).card = 1 → (B.filter (fun z => p.2 ≤ z)).card = 1 → p.1 = 1) := by
  obtain ⟨hc1, hck⟩ := hcs.c_mem p hpP
  obtain ⟨hdk, hdn⟩ := hcs.d_mem p hpP
  obtain ⟨hcA, hcB, -, -⟩ := hcs.notin p hpP
  have hA := hcs.cntA p hpP
  have hB := hcs.cntB p hpP
  -- the elements of a set avoiding `c` that are at most `c` lie in `[1, c - 1]`
  have low : ∀ X : Finset ℕ, (∀ x ∈ X, 1 ≤ x) → p.1 ∉ X →
      (X.filter (fun z => z ≤ p.1)).card ≤ p.1 - 1 := by
    intro X hX hcX
    calc (X.filter (fun z => z ≤ p.1)).card ≤ (Finset.Icc 1 (p.1 - 1)).card := by
          apply Finset.card_le_card
          intro z hz
          rw [Finset.mem_filter] at hz
          rw [Finset.mem_Icc]
          have h1 := hX z hz.1
          have hne : z ≠ p.1 := fun h => hcX (h ▸ hz.1)
          omega
      _ = p.1 - 1 := by simp
  -- `[d, c] ∩ X ⊆ (X ∩ [d, n]) ∪ (X ∩ [1, c])`
  have split : ∀ X : Finset ℕ, (X.filter (fun z => inDC p.1 p.2 z)).card ≤
      (X.filter (fun z => p.2 ≤ z)).card + (X.filter (fun z => z ≤ p.1)).card := by
    intro X
    calc (X.filter (fun z => inDC p.1 p.2 z)).card
        ≤ (X.filter (fun z => p.2 ≤ z) ∪ X.filter (fun z => z ≤ p.1)).card := by
          apply Finset.card_le_card
          intro z hz
          rw [Finset.mem_filter] at hz
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          rcases (show p.2 ≤ z ∨ z ≤ p.1 from hz.2) with h | h
          · exact Or.inl ⟨hz.1, h⟩
          · exact Or.inr ⟨hz.1, h⟩
      _ ≤ _ := Finset.card_union_le _ _
  have hAp : ∀ x ∈ A, 1 ≤ x := fun x hx => (hp.1.1 x hx).1
  have hBp : ∀ x ∈ B, 1 ≤ x := fun x hx => (hp.2.1.1 x hx).1
  have lA := low A hAp hcA
  have lB := low B hBp hcB
  have sA := split A
  have sB := split B
  refine ⟨?_, ?_, ?_⟩
  · have hpos : 0 < (A.filter (fun z => p.2 ≤ z)).card := by omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at ha
    exact ⟨a, ha.1, ha.2⟩
  · have hpos : 0 < (B.filter (fun z => p.2 ≤ z)).card := by omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at hb
    exact ⟨b, hb.1, hb.2⟩
  · intro h1 h2
    have hdisj : Disjoint (A.filter (fun z => z ≤ p.1)) (B.filter (fun z => z ≤ p.1)) :=
      Finset.disjoint_filter_filter hp.2.2
    have hU := low (A ∪ B)
      (fun x hx => (Finset.mem_union.mp hx).elim (hAp x) (hBp x))
      (fun h => (Finset.mem_union.mp h).elim hcA hcB)
    rw [Finset.filter_union, Finset.card_union_of_disjoint hdisj] at hU
    omega

/-- **Lemma 9.3.** An alternator of a pair in `C_n` is an alternator of the same pair in `C_{n+1}`, and all its
elements `d_i` are at most `n`. -/
theorem L1 {n k : ℕ} {A B : Finset ℕ} {P : List (ℕ × ℕ)} (hp : IsPair n k A B)
    (h : Alternator n k A B P) :
    IsPair (n + 1) k A B ∧ Alternator (n + 1) k A B P ∧ ∀ p ∈ P, p.2 ≤ n := by
  have hV : ∀ X : Finset ℕ, IsV n k X → IsV (n + 1) k X := by
    rintro X ⟨h1, h2, h3, -⟩
    refine ⟨fun x hx => ⟨(h1 x hx).1, by have := (h1 x hx).2; omega⟩, h2, h3, ?_⟩
    rintro ⟨hn, -⟩
    have := (h1 _ hn).2
    omega
  obtain ⟨hcs, halt⟩ := h
  refine ⟨⟨hV A hp.1, hV B hp.2.1, hp.2.2⟩, ⟨?_, halt⟩, fun p hpP => (hcs.d_mem p hpP).2⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hcs
  exact ⟨c1, c2, c3, fun p hpP => ⟨(c4 p hpP).1, by have := (c4 p hpP).2; omega⟩, c5, c6, c7⟩

/-- Lemma 9.3 for almost-interlacing pairs. -/
theorem almostInter_succ {n k : ℕ} {A B : Finset ℕ} (h : AlmostInter n k A B) : AlmostInter (n + 1) k A B := by
  obtain ⟨hp, P, hP⟩ := h
  obtain ⟨hp', hP', -⟩ := L1 hp hP
  exact ⟨hp', P, hP'⟩

end SGCrit.QGXG
