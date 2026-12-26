import SGCrit.Ordered.Tucker
import SGCrit.Ordered.Word
import SGCrit.QGXG.CoreDown

/-!
# The chromatic number of `LG(n,k)` (Theorem 1.6 of version 7 of the note, first statement)

The labels (Section 10 of the note). Let `c` be a colouring of the vertices of `LG(n,k)`, with `c = 0` on the sets that are not
vertices. A nonzero sign vector `X` on `n` coordinates gets as sign its first sign (`fs`), and as number (`lab`) the number of its
blocks minus `1` if it has at most `2k - 2` blocks, and `2k - 2 + c(v(X))` otherwise, where `v(X)` consists of the first elements of
the blocks `1, 3, …, 2k - 1` of `X` (`vs`). If `X ≤ Y` have different first signs, `Y` has more blocks than `X`, and if both have at
least `2k - 1` blocks, then `v(Y) → v(X)`, so that `v(X)` and `v(Y)` have different colours if `c` is proper. So comparable vectors with
the same number have the same sign (`lab_ok`, Lemma 10.5 of the note). The labelling is similar to the one in F. Meunier's proof of
Schrijver's theorem from Tucker's lemma (J. Combin. Theory Ser. A 118 (2011) 1820–1828; see also `SGCrit.Fan.Bound`); Section 10 of the
note compares them.

Lower bound: for a proper colouring with `n - 2k + 1` colours the numbers are smaller than `n - 1`, and Tucker's lemma gives
`n ≤ n - 1`, a contradiction.

The sets `v(X)` and `v(Y)` have no two consecutive elements, but such a set may contain both `1` and `n`; it is then not a vertex
of `SG(n,k)`. This does not happen if `X ≤ Y` have different first signs and at least `2k - 1` blocks each (`isV_vs`; cf. Lemma
10.2 of the note).

The upper bound is the colouring by the largest element, as for Kneser graphs.
-/

namespace SGCrit.Ordered

open SGCrit.Fan (st st_flip one_le_st)
open SGCrit.QGXG (IsV Vtx sup_facts)

/-! ### The word of a sign vector -/

/-- The word of the sign vector `X`. -/
def wd (X : SV) (t : ℕ) : Option Bool := if t ∈ X.1 then some true else if t ∈ X.2 then some false else none

theorem wd_pos {X : SV} {t : ℕ} (h : t ∈ X.1) : wd X t = some true := ite_eq_left h

theorem wd_neg {X : SV} {t : ℕ} (hd : Disjoint X.1 X.2) (h : t ∈ X.2) : wd X t = some false := by
  unfold wd
  rw [ite_eq_right (fun h1 => Finset.disjoint_left.mp hd h1 h), ite_eq_left h]

theorem mem_of_wd {X : SV} {t : ℕ} {b : Bool} (h : wd X t = some b) : t ∈ X.1 ∨ t ∈ X.2 := by
  unfold wd at h
  by_cases h1 : t ∈ X.1
  · exact Or.inl h1
  · rw [ite_eq_right h1] at h
    by_cases h2 : t ∈ X.2
    · exact Or.inr h2
    · rw [ite_eq_right h2] at h
      cases h

theorem wd_mono {X Y : SV} (hY : Disjoint Y.1 Y.2) (h : X ≤ Y) : ∀ t b, wd X t = some b → wd Y t = some b := by
  intro t b hb
  unfold wd at hb
  by_cases h1 : t ∈ X.1
  · rw [ite_eq_left h1] at hb
    rw [wd_pos (h.1 h1), hb]
  · rw [ite_eq_right h1] at hb
    by_cases h2 : t ∈ X.2
    · rw [ite_eq_left h2] at hb
      rw [wd_neg hY (h.2 h2), hb]
    · rw [ite_eq_right h2] at hb
      cases hb

theorem wd_swap {X : SV} (hX : Disjoint X.1 X.2) (t : ℕ) : wd X.swap t = (wd X t).map not := by
  by_cases h1 : t ∈ X.1
  · rw [wd_pos h1, wd_neg (X := X.swap) hX.symm h1]
    rfl
  · by_cases h2 : t ∈ X.2
    · rw [wd_neg hX h2, wd_pos (X := X.swap) h2]
      rfl
    · have e1 : wd X t = none := by
        unfold wd
        rw [ite_eq_right h1, ite_eq_right h2]
      have e2 : wd X.swap t = none := by
        unfold wd
        rw [ite_eq_right (show ¬ t ∈ X.swap.1 from h2), ite_eq_right (show ¬ t ∈ X.swap.2 from h1)]
      rw [e1, e2]
      rfl

/-- The number of blocks of `X` (a sign vector on the coordinates `1, …, n`). -/
def alt (n : ℕ) (X : SV) : ℕ := (st (wd X) (n + 1)).1

/-- The first sign of `X`. -/
def fs (n : ℕ) (X : SV) : Bool := ps (st (wd X) (n + 1))

theorem one_le_alt {n : ℕ} {X : SV} (hX : Vec n X) : 1 ≤ alt n X := by
  obtain ⟨hd, ⟨x, hx⟩, hr⟩ := hX
  have h1 := (hr x hx).2
  rcases hx with h | h
  · exact one_le_st (wd_pos h) (n + 1) (Nat.lt_succ_of_le h1)
  · exact one_le_st (wd_neg hd h) (n + 1) (Nat.lt_succ_of_le h1)

theorem cnt_swap {n : ℕ} {X : SV} (hX : Vec n X) (t : ℕ) : (st (wd X.swap) t).1 = (st (wd X) t).1 :=
  (st_flip (wd_swap hX.1) t).1

theorem alt_swap {n : ℕ} {X : SV} (hX : Vec n X) : alt n X.swap = alt n X := cnt_swap hX (n + 1)

theorem fs_swap {n : ℕ} {X : SV} (hX : Vec n X) : fs n X.swap = !fs n X := by
  obtain ⟨h1, h2⟩ := st_flip (wd_swap hX.1) (n + 1)
  have h3 := h2 (one_le_alt hX)
  unfold fs ps
  rw [h1, h3]
  by_cases h4 : (st (wd X) (n + 1)).1 % 2 = 1
  · rw [ite_eq_left h4, ite_eq_left h4]
  · rw [ite_eq_right h4, ite_eq_right h4]

/-! ### The vertices `v(X)` and `v(Y)` -/

section Pair

variable {n k : ℕ} {X Y : SV}

theorem vs_range (hX : Vec n X) (h : 2 * k ≤ alt n X + 1) {t : ℕ} (ht : t ∈ vs (wd X) k) : 1 ≤ t ∧ t ≤ n :=
  hX.2.2 t (mem_of_wd (vs_sign (T := n + 1) h ht).2)

/-- If `X ≤ Y` have different first signs and at least `2k - 1` blocks each, then `v(X)` and `v(Y)` are vertices of `SG(n,k)`. -/
theorem isV_vs (hX : Vec n X) (hY : Vec n Y) (hXY : X ≤ Y) (hne : fs n X ≠ fs n Y) (h1 : 2 * k ≤ alt n X + 1)
    (h2 : 2 * k ≤ alt n Y + 1) : IsV n k (vs (wd X) k) ∧ IsV n k (vs (wd Y) k) := by
  have hm := wd_mono hY.1 hXY
  constructor
  · refine ⟨fun x hx => vs_range hX h1 hx, vs_card (T := n + 1) h1, fun x hx => vs_sep (T := n + 1) h1 hx, ?_⟩
    rintro ⟨-, h3⟩
    obtain ⟨i, hi, -⟩ := mem_vs.mp h3
    have h4 := first_lt (T := n + 1) hm hne h1 h3
    have h5 : fe (wd Y) 1 ∈ vs (wd Y) k := mem_vs.mpr ⟨0, by omega, rfl⟩
    have h6 := (vs_range hY h2 h5).1
    omega
  · refine ⟨fun x hx => vs_range hY h2 hx, vs_card (T := n + 1) h2, fun x hx => vs_sep (T := n + 1) h2 hx, ?_⟩
    rintro ⟨h3, -⟩
    obtain ⟨i, hi, -⟩ := mem_vs.mp h3
    have h4 := lt_last (T := n + 1) hm hne h1 h2 h3
    have h5 : fe (wd X) (2 * (k - 1) + 1) ∈ vs (wd X) k := mem_vs.mpr ⟨k - 1, by omega, rfl⟩
    have h6 := (vs_range hX h1 h5).2
    omega

end Pair

/-! ### The labels -/

/-- The number of the label of `X`, for a function `c` on the finite sets: the number of blocks minus `1` if `X` has at most `2k - 2`
blocks, and `2k - 2 + c(v(X))` otherwise. (The colours of the note are positive. For the colours `c + 1`, the absolute value
of the label in the note is this number plus `1`.) -/
noncomputable def lab (n k : ℕ) (c : Finset ℕ → ℕ) (X : SV) : ℕ :=
  if alt n X ≤ 2 * k - 2 then alt n X - 1 else 2 * k - 2 + c (vs (wd X) k)

/-- Opposite vectors have the same number. -/
theorem lab_swap {n k : ℕ} (c : Finset ℕ → ℕ) {X : SV} (hX : Vec n X) : lab n k c X.swap = lab n k c X := by
  unfold lab
  rw [alt_swap hX, vs_congr (cnt_swap hX) k]

/-- **Lemma 10.5 of the note**: if vertices `A` and `B` of `SG(n,k)` with `A → B` have different colours, then comparable vectors with
the same number have the same first sign. -/
theorem lab_ok {n k : ℕ} (hk : 1 ≤ k) {c : Finset ℕ → ℕ} (hc : ∀ A B, IsV n k A → IsV n k B → Arrow A B → c A ≠ c B) {X Y : SV}
    (hX : Vec n X) (hY : Vec n Y) (hXY : X ≤ Y) (he : lab n k c X = lab n k c Y) : fs n X = fs n Y := by
  by_contra hne
  have hm := wd_mono hY.1 hXY
  have h1 := one_le_alt hX
  have h2 : alt n X + 1 ≤ alt n Y := more_blocks (T := n + 1) hm hne le_rfl h1
  unfold lab at he
  by_cases h3 : alt n X ≤ 2 * k - 2
  · rw [ite_eq_left h3] at he
    by_cases h4 : alt n Y ≤ 2 * k - 2
    · rw [ite_eq_left h4] at he
      omega
    · rw [ite_eq_right h4] at he
      omega
  · have h4 : ¬ alt n Y ≤ 2 * k - 2 := by omega
    rw [ite_eq_right h3, ite_eq_right h4] at he
    have h5 : 2 * k ≤ alt n X + 1 := by omega
    have h6 : 2 * k ≤ alt n Y + 1 := by omega
    obtain ⟨vX, vY⟩ := isV_vs hX hY hXY hne h5 h6
    exact hc _ _ vY vX (arrow_vs (T := n + 1) hm hne hk h5 h6) (by omega)

/-! ### The lower bound -/

/-- **`LG(n,k)` has no proper colouring with `n - 2k + 1` colours**, for `n ≥ 2k ≥ 2`. -/
theorem lg_not_colorable {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) : ¬ (LG n k).Colorable (n - 2 * k + 1) := by
  classical
  rintro ⟨C⟩
  obtain ⟨c, hc⟩ : ∃ c : Finset ℕ → ℕ, ∀ A, c A = if h : IsV n k A then (C ⟨A, h⟩).val else 0 := ⟨_, fun _ => rfl⟩
  have hcT : ∀ A, c A < n - 2 * k + 1 := by
    intro A
    rw [hc]
    split_ifs with h
    · exact (C ⟨A, h⟩).isLt
    · omega
  have hcp : ∀ A B, IsV n k A → IsV n k B → Arrow A B → c A ≠ c B := by
    intro A B hA hB hAB he
    rw [hc, hc, dite_eq_left hA, dite_eq_left hB] at he
    have h1 : (LG n k).Adj ⟨A, hA⟩ ⟨B, hB⟩ := Or.inl hAB
    exact C.valid h1 (Fin.ext he)
  have hb : ∀ X, Vec n X → lab n k c X < n - 1 := by
    intro X _
    have h1 := hcT (vs (wd X) k)
    unfold lab
    split_ifs <;> omega
  have h := tucker (n := n) (N := n - 1) (fs n) (lab n k c) hb (fun X hX => fs_swap hX) (fun X hX => lab_swap c hX)
    (fun X Y hX hY hXY he => lab_ok hk hcp hX hY hXY he)
  omega

/-! ### The upper bound and the chromatic number -/

/-- A graph on the vertices of `SG(n,k)` in which adjacent vertices are disjoint has a proper colouring with `n - 2k + 2`
colours: colour `A` by `max (max A) (2k - 1) - (2k - 1)`. -/
theorem colorable_of_disjoint {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) {G : SimpleGraph (Vtx n k)}
    (hG : ∀ A B, G.Adj A B → Disjoint A.1 B.1) : G.Colorable (n - 2 * k + 2) := by
  have hsup_le : ∀ A : Vtx n k, A.1.sup id ≤ n := fun A => Finset.sup_le (fun x hx => (A.2.1 x hx).2)
  have hsup_mem : ∀ A : Vtx n k, A.1.sup id ∈ A.1 := fun A => (sup_facts (A.2.nonempty hk)).1
  have hbound : ∀ A : Vtx n k, max (A.1.sup id) (2 * k - 1) - (2 * k - 1) < n - 2 * k + 2 := by
    intro A
    have hm : max (A.1.sup id) (2 * k - 1) ≤ n := max_le (hsup_le A) (by omega)
    omega
  refine ⟨SimpleGraph.Coloring.mk (fun A => ⟨max (A.1.sup id) (2 * k - 1) - (2 * k - 1), hbound A⟩) ?_⟩
  intro A B hAB heq
  have hdj := hG A B hAB
  have heq' : max (A.1.sup id) (2 * k - 1) - (2 * k - 1) = max (B.1.sup id) (2 * k - 1) - (2 * k - 1) :=
    congrArg Fin.val heq
  rcases Nat.lt_or_ge (2 * k - 1) (A.1.sup id) with hA | hA
  · have hAB' : A.1.sup id = B.1.sup id := by
      rcases Nat.lt_or_ge (2 * k - 1) (B.1.sup id) with hB | hB
      · rw [max_eq_left hA.le, max_eq_left hB.le] at heq'
        omega
      · rw [max_eq_left hA.le, max_eq_right hB] at heq'
        omega
    exact Finset.disjoint_left.mp hdj (hsup_mem A) (hAB' ▸ hsup_mem B)
  · have hB : B.1.sup id ≤ 2 * k - 1 := by
      by_contra hB
      have hB' := not_le.mp hB
      rw [max_eq_right hA, max_eq_left hB'.le] at heq'
      omega
    have hsub : A.1 ∪ B.1 ⊆ Finset.Icc 1 (2 * k - 1) := by
      intro z hz
      rw [Finset.mem_Icc]
      rcases Finset.mem_union.mp hz with h | h
      · exact ⟨(A.2.1 z h).1, (Finset.le_sup (f := id) h).trans hA⟩
      · exact ⟨(B.2.1 z h).1, (Finset.le_sup (f := id) h).trans hB⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdj, A.2.2.1, B.2.2.1, Nat.card_Icc] at hcard
    omega

/-- **Theorem 1.6 of the note, first statement**: `χ(LG(n,k)) = n - 2k + 2`. -/
theorem lg_chromatic : stmt_lg_chromatic := by
  intro n k hk hn
  have hG : ∀ A B, (LG n k).Adj A B → Disjoint A.1 B.1 := by
    rintro A B (h | h)
    · exact h.1
    · exact h.1.symm
  apply le_antisymm (colorable_of_disjoint hk hn hG).chromaticNumber_le
  have h3 : ((n - 2 * k + 1 : ℕ) : ℕ∞) < (LG n k).chromaticNumber :=
    not_le.mp (fun h => lg_not_colorable hk hn (SimpleGraph.chromaticNumber_le_iff_colorable.mp h))
  have e : ((n - 2 * k + 2 : ℕ) : ℕ∞) = ((n - 2 * k + 1 : ℕ) : ℕ∞) + 1 := by
    push_cast
    ring
  rw [e]
  exact (ENat.add_one_le_iff (ENat.natCast_ne_top _)).2 h3

end SGCrit.Ordered
