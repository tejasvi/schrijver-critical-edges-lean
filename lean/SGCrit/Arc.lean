import SGCrit.Lemma51

/-!
# Rotations, interlacing, and arcs inside `V ∪ W` (Section 5 of the note)

* Rotations: `fwd` is invariant under `rot r` (`fwd_rot`), so rotations preserve interlacing
  (`Interlacing.rotSet`); they are automorphisms of `SG(n,k)`, so a colouring of `SG(n,k) - (rV)(rW)` pulls back to
  `SG(n,k) - VW` (`colorable_of_rot`).
* `Interlacing.alt_nbr`: for an interlacing edge, the two neighbours of a position `c ∉ V ∪ W` that lie in `V ∪ W`
  lie one in `V` and one in `W`.
* Arcs: `arcSet lo hi` is the set of positions `lo < x < hi`. For a special edge `{X, Y}`, the agreement of `X`
  with `V` is constant along an arc of positions in `V ∪ W` (`agr_arc`); this is the statement of the note that
  `X ∩ P` is `V ∩ P` or `W ∩ P` for every component `P`. `flipL V W A` agrees with `V` outside `A` and with `W` on
  `A`. Flipping an arc of odd length never gives a `k`-set (`card_ne_of_odd`, `card_ne_of_odd'`); flipping an arc
  of even length whose two neighbours lie outside `V ∪ W` gives a special edge (`flip_special`).
-/

namespace SGCrit

variable {n k : ℕ}

/-! ### Forward distance and rotations -/

theorem fwd_eq (x y : Fin n) : fwd x y = if x.val ≤ y.val then y.val - x.val else y.val + n - x.val := by
  have hx := x.isLt
  have hy := y.isLt
  unfold fwd
  split_ifs with h
  · rw [show y.val + n - x.val = (y.val - x.val) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

theorem fwd_rot (r : ℕ) (x y : Fin n) : fwd (rot r x) (rot r y) = fwd x y := by
  have hx := x.isLt
  have hy := y.isLt
  have hn : 0 < n := by omega
  have h1 : (x.val + r) % n < n := Nat.mod_lt _ hn
  have h2 : ((y.val + r) % n + n - (x.val + r) % n + (x.val + r) % n) % n
      = (y.val + n - x.val + (x.val + r) % n) % n := by
    rw [Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_mod, Nat.add_mod_mod,
      show y.val + n - x.val + (x.val + r) = y.val + r + n by omega, Nat.add_mod_right]
  show ((y.val + r) % n + n - (x.val + r) % n) % n = (y.val + n - x.val) % n
  exact Nat.ModEq.add_right_cancel' _ h2

theorem rot_rot (a b : ℕ) (x : Fin n) : rot a (rot b x) = rot (b + a) x := by
  apply Fin.ext
  show ((x.val + b) % n + a) % n = (x.val + (b + a)) % n
  rw [Nat.mod_add_mod, Nat.add_assoc]

theorem rot_of_add {a b : ℕ} (h : b + a = n) (x : Fin n) : rot a (rot b x) = x := by
  rw [rot_rot, h]
  apply Fin.ext
  show (x.val + n) % n = x.val
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]

theorem mem_rotSet_iff {r : ℕ} (hr : r ≤ n) {S : Finset (Fin n)} {x : Fin n} :
    x ∈ rotSet r S ↔ rot (n - r) x ∈ S := by
  have hx : rot r (rot (n - r) x) = x := rot_of_add (by omega) x
  conv_lhs => rw [← hx]
  exact rot_mem_rotSet

/-- Rotation of a vertex of `SG(n,k)`. -/
def rotV (r : ℕ) (U : SGVert n k) : SGVert n k :=
  ⟨rotSet r U.1, (card_rotSet r U.1).trans U.2.1, U.2.2.rotSet r⟩

theorem rotV_injective (r : ℕ) : Function.Injective (rotV r : SGVert n k → SGVert n k) := fun _ _ h =>
  Subtype.ext (rotSet_injective r (congrArg Subtype.val h))

theorem rotV_adj (r : ℕ) {U U' : SGVert n k} (h : (SG n k).Adj U U') : (SG n k).Adj (rotV r U) (rotV r U') :=
  ⟨fun e => h.1 (rotV_injective r e), disjoint_rotSet.mpr h.2⟩

/-- A colouring of `SG(n,k) - (rV)(rW)` pulls back to `SG(n,k) - VW` along the rotation `r`. -/
theorem colorable_of_rot (r : ℕ) {V W : SGVert n k} {m : ℕ}
    (h : ((SG n k).deleteEdges {s(rotV r V, rotV r W)}).Colorable m) :
    ((SG n k).deleteEdges {s(V, W)}).Colorable m := by
  obtain ⟨C⟩ := h
  refine ⟨SimpleGraph.Coloring.mk (fun U => C (rotV r U)) ?_⟩
  intro U U' hUU'
  rw [SimpleGraph.deleteEdges_adj] at hUU'
  obtain ⟨hadj, hnot⟩ := hUU'
  apply C.valid
  rw [SimpleGraph.deleteEdges_adj]
  refine ⟨rotV_adj r hadj, ?_⟩
  intro hmem
  apply hnot
  rw [Set.mem_singleton_iff] at hmem ⊢
  rcases Sym2.eq_iff.mp hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [rotV_injective r h1, rotV_injective r h2]
  · rw [rotV_injective r h1, rotV_injective r h2, Sym2.eq_swap]

/-- Rotations preserve interlacing. -/
theorem Interlacing.rotSet {V W : Finset (Fin n)} (h : Interlacing V W) (r : ℕ) :
    Interlacing (rotSet r V) (rotSet r W) := by
  constructor
  · intro x hx x' hx' hne
    obtain ⟨u, hu, rfl⟩ := mem_rotSet.mp hx
    obtain ⟨u', hu', rfl⟩ := mem_rotSet.mp hx'
    obtain ⟨y, hy, h1, h2⟩ := h.1 u hu u' hu' (fun e => hne (by rw [e]))
    refine ⟨rot r y, rot_mem_rotSet.mpr hy, ?_, ?_⟩
    · rw [fwd_rot]
      exact h1
    · rw [fwd_rot, fwd_rot]
      exact h2
  · intro y hy y' hy' hne
    obtain ⟨u, hu, rfl⟩ := mem_rotSet.mp hy
    obtain ⟨u', hu', rfl⟩ := mem_rotSet.mp hy'
    obtain ⟨x, hx, h1, h2⟩ := h.2 u hu u' hu' (fun e => hne (by rw [e]))
    refine ⟨rot r x, rot_mem_rotSet.mpr hx, ?_, ?_⟩
    · rw [fwd_rot]
      exact h1
    · rw [fwd_rot, fwd_rot]
      exact h2

/-! ### Interlacing -/

/-- If `q ∈ V ∪ W` and no position strictly between `p` and `q` (going forward from `p`) lies in `V ∪ W`, then
`p ∈ V` gives `q ∈ W` and `p ∈ W` gives `q ∈ V`. -/
theorem Interlacing.alt {V W : Finset (Fin n)} (h : Interlacing V W) {p q : Fin n}
    (hq : q ∈ V ∪ W) (hpq : p ≠ q) (hbet : ∀ t : Fin n, 0 < fwd p t → fwd p t < fwd p q → t ∉ V ∪ W) :
    (p ∈ V → q ∈ W) ∧ (p ∈ W → q ∈ V) := by
  constructor
  · intro hpV
    by_contra hqW
    have hqV : q ∈ V := by
      rcases Finset.mem_union.mp hq with h' | h'
      · exact h'
      · exact absurd h' hqW
    obtain ⟨y, hy, h1, h2⟩ := h.1 p hpV q hqV hpq
    exact hbet y h1 h2 (Finset.mem_union_right _ hy)
  · intro hpW
    by_contra hqV
    have hqW : q ∈ W := by
      rcases Finset.mem_union.mp hq with h' | h'
      · exact absurd h' hqV
      · exact h'
    obtain ⟨x, hx, h1, h2⟩ := h.2 p hpW q hqW hpq
    exact hbet x h1 h2 (Finset.mem_union_left _ hx)

/-- Alternation across a position `c ∉ V ∪ W` (applied below when both neighbours `c - 1` and `c + 1` lie in
`V ∪ W`). -/
theorem Interlacing.alt_nbr {V W : Finset (Fin n)} (h : Interlacing V W) (hn : 3 ≤ n) {c : Fin n}
    (hc : c ∉ V ∪ W) (hq : cycSucc c ∈ V ∪ W) :
    (cycPred c ∈ V → cycSucc c ∈ W) ∧ (cycPred c ∈ W → cycSucc c ∈ V) := by
  refine h.alt hq (cycPred_ne_cycSucc hn) ?_
  intro t h1 h2
  suffices ht : t = c by
    rw [ht]
    exact hc
  have hc' := c.isLt
  have ht' := t.isLt
  have hpv : (cycPred c).val = if c.val = 0 then n - 1 else c.val - 1 := by
    split_ifs with h0
    · exact cycPred_val_of_zero h0
    · exact cycPred_val_of_pos (Nat.pos_of_ne_zero h0)
  have hqv : (cycSucc c).val = if c.val + 1 = n then 0 else c.val + 1 := by
    split_ifs with h0
    · exact cycSucc_val_of_eq h0
    · exact cycSucc_val_of_lt (by omega)
  simp only [fwd_eq] at h1 h2
  apply Fin.ext
  split_ifs at hpv hqv h1 h2 <;> omega

/-! ### Arcs -/

/-- The positions `x` with `lo < x < hi`. -/
def arcSet (lo hi : ℕ) : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => lo < x.val ∧ x.val < hi)

theorem mem_arcSet {lo hi : ℕ} {x : Fin n} : x ∈ (arcSet lo hi : Finset (Fin n)) ↔ lo < x.val ∧ x.val < hi := by
  simp only [arcSet, Finset.mem_filter, Finset.mem_univ, true_and]

theorem card_arcSet {lo hi : ℕ} (hhi : hi ≤ n) : (arcSet lo hi : Finset (Fin n)).card = hi - lo - 1 := by
  have e : (arcSet lo hi : Finset (Fin n)).map Fin.valEmbedding = Finset.Ioo lo hi := by
    ext y
    simp only [Finset.mem_map, mem_arcSet, Fin.valEmbedding_apply, Finset.mem_Ioo]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      exact ⟨⟨y, by omega⟩, hy, rfl⟩
  rw [← Finset.card_map, e, Nat.card_Ioo]

/-- Within `V ∪ W`, the agreement of an end `X` of a special edge with `V` is the same at consecutive
positions. -/
theorem agr_succ {V W : SGVert n k} (hd : Disjoint V.1 W.1) {X Y : Finset (Fin n)}
    (hs : IsSpecialPair k V.1 W.1 X Y) {x : Fin n} (hx : x ∈ V.1 ∪ W.1) (hx' : cycSucc x ∈ V.1 ∪ W.1) :
    ((x ∈ X ↔ x ∈ V.1) ↔ (cycSucc x ∈ X ↔ cycSucc x ∈ V.1)) := by
  have hU := hs.union V.2.1 W.2.1 hd
  have e1 : x ∈ X ↔ cycSucc x ∉ X := by
    constructor
    · exact hs.2.2.2.2.2.1 x
    · intro h
      have h1 : cycSucc x ∈ Y := (hs.mem_right V.2.1 W.2.1 hd).mpr ⟨hx', h⟩
      have h2 : x ∉ Y := fun hy => hs.2.2.2.2.2.2 x hy h1
      rw [← hU, Finset.mem_union] at hx
      rcases hx with h3 | h3
      · exact h3
      · exact absurd h3 h2
  have e2 : x ∈ V.1 ↔ cycSucc x ∉ V.1 := by
    constructor
    · exact V.2.2 x
    · intro h
      have h1 : cycSucc x ∈ W.1 := by
        rcases Finset.mem_union.mp hx' with h3 | h3
        · exact absurd h3 h
        · exact h3
      rcases Finset.mem_union.mp hx with h3 | h3
      · exact h3
      · exact absurd h1 (W.2.2 x h3)
  rw [e1, e2]
  exact not_iff_not

/-- Along an arc `lo < x < hi` of positions in `V ∪ W`, an end `X` of a special edge agrees with
`V` everywhere or nowhere. -/
theorem agr_arc {V W : SGVert n k} (hd : Disjoint V.1 W.1) {X Y : Finset (Fin n)}
    (hs : IsSpecialPair k V.1 W.1 X Y) {lo hi : ℕ}
    (hin : ∀ x : Fin n, lo < x.val → x.val < hi → x ∈ V.1 ∪ W.1) (x₀ : Fin n) (hx₀ : x₀.val = lo + 1) :
    ∀ x : Fin n, lo < x.val → x.val < hi → ((x ∈ X ↔ x ∈ V.1) ↔ (x₀ ∈ X ↔ x₀ ∈ V.1)) := by
  have key : ∀ j : ℕ, ∀ x : Fin n, x.val = lo + 1 + j → x.val < hi →
      ((x ∈ X ↔ x ∈ V.1) ↔ (x₀ ∈ X ↔ x₀ ∈ V.1)) := by
    intro j
    induction j with
    | zero =>
      intro x hx _
      rw [show x = x₀ from Fin.ext (by omega)]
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
      rw [← hyx, ← agr_succ hd hs hyin hxin]
      exact ih _ rfl (by show lo + 1 + j < hi; omega)
  intro x h1 h2
  exact key (x.val - lo - 1) x (by omega) h2

/-- `flipL V W A` agrees with `V` outside `A` and with `W` on `A`. -/
def flipL (V W A : Finset (Fin n)) : Finset (Fin n) := V.filter (· ∉ A) ∪ W.filter (· ∈ A)

theorem mem_flipL {V W A : Finset (Fin n)} {x : Fin n} :
    x ∈ flipL V W A ↔ (x ∈ V ∧ x ∉ A) ∨ (x ∈ W ∧ x ∈ A) := by
  simp only [flipL, Finset.mem_union, Finset.mem_filter]

theorem flipL_empty {V W : Finset (Fin n)} : flipL V W ∅ = V := by
  ext x
  rw [mem_flipL]
  simp

theorem card_flipL {V W A : Finset (Fin n)} :
    (flipL V W A).card = (V.filter (· ∉ A)).card + (W.filter (· ∈ A)).card := by
  unfold flipL
  apply Finset.card_union_of_disjoint
  rw [Finset.disjoint_left]
  intro x h1 h2
  rw [Finset.mem_filter] at h1 h2
  exact h1.2 h2.2

theorem eq_V_of {V W Z : Finset (Fin n)} (hZ : Z ⊆ V ∪ W) (h : ∀ x ∈ V ∪ W, (x ∈ Z ↔ x ∈ V)) : Z = V := by
  ext x
  by_cases hx : x ∈ V ∪ W
  · exact h x hx
  · exact ⟨fun h' => absurd (hZ h') hx, fun h' => absurd (Finset.mem_union_left _ h') hx⟩

theorem eq_W_of {V W Z : Finset (Fin n)} (hd : Disjoint V W) (hZ : Z ⊆ V ∪ W)
    (h : ∀ x ∈ V ∪ W, ¬ (x ∈ Z ↔ x ∈ V)) : Z = W := by
  ext x
  by_cases hx : x ∈ V ∪ W
  · have h1 := h x hx
    have h2 := Finset.mem_union.mp hx
    have h3 : x ∈ V → x ∉ W := fun h' => Finset.disjoint_left.mp hd h'
    tauto
  · exact ⟨fun h' => absurd (hZ h') hx, fun h' => absurd (Finset.mem_union_right _ h') hx⟩

theorem eq_flip_of {V W Z A : Finset (Fin n)} (hd : Disjoint V W) (hZ : Z ⊆ V ∪ W)
    (h : ∀ x ∈ V ∪ W, ((x ∈ Z ↔ x ∈ V) ↔ x ∉ A)) : Z = flipL V W A := by
  ext x
  rw [mem_flipL]
  by_cases hx : x ∈ V ∪ W
  · have h1 := h x hx
    have h2 := Finset.mem_union.mp hx
    have h3 : x ∈ V → x ∉ W := fun h' => Finset.disjoint_left.mp hd h'
    tauto
  · constructor
    · intro h'
      exact absurd (hZ h') hx
    · rintro (⟨h', -⟩ | ⟨h', -⟩)
      · exact absurd (Finset.mem_union_left _ h') hx
      · exact absurd (Finset.mem_union_right _ h') hx

theorem eq_flip'_of {V W Z A : Finset (Fin n)} (hd : Disjoint V W) (hZ : Z ⊆ V ∪ W)
    (h : ∀ x ∈ V ∪ W, ((x ∈ Z ↔ x ∈ V) ↔ x ∈ A)) : Z = flipL W V A := by
  ext x
  rw [mem_flipL]
  by_cases hx : x ∈ V ∪ W
  · have h1 := h x hx
    have h2 := Finset.mem_union.mp hx
    have h3 : x ∈ V → x ∉ W := fun h' => Finset.disjoint_left.mp hd h'
    tauto
  · constructor
    · intro h'
      exact absurd (hZ h') hx
    · rintro (⟨h', -⟩ | ⟨h', -⟩)
      · exact absurd (Finset.mem_union_right _ h') hx
      · exact absurd (Finset.mem_union_left _ h') hx

/-- Flipping a single arc of odd length (that is, agreeing with `V` exactly outside it) never gives a `k`-set. -/
theorem card_ne_of_odd {V W Z : Finset (Fin n)} (hd : Disjoint V W) (hV : V.card = k) {lo hi : ℕ}
    (hhi : hi ≤ n) (hodd : (hi - lo - 1) % 2 = 1) (hin : ∀ x : Fin n, lo < x.val → x.val < hi → x ∈ V ∪ W)
    (hZ : Z ⊆ V ∪ W) (hagr : ∀ x ∈ V ∪ W, ((x ∈ Z ↔ x ∈ V) ↔ x ∉ arcSet lo hi)) : Z.card ≠ k := by
  have hAc : (arcSet lo hi : Finset (Fin n)).card = hi - lo - 1 := card_arcSet hhi
  have fact : ∀ x : Fin n, (x ∈ V → x ∉ W) ∧ (x ∈ Z → x ∈ V ∨ x ∈ W) ∧
      (x ∈ arcSet lo hi → x ∈ V ∨ x ∈ W) ∧ ((x ∈ V ∨ x ∈ W) → ((x ∈ Z ↔ x ∈ V) ↔ x ∉ arcSet lo hi)) := by
    intro x
    refine ⟨fun h => Finset.disjoint_left.mp hd h, fun h => Finset.mem_union.mp (hZ h), fun h => ?_,
      fun h => hagr x (Finset.mem_union.mpr h)⟩
    rw [mem_arcSet] at h
    exact Finset.mem_union.mp (hin x h.1 h.2)
  have e1 : Z.filter (· ∈ arcSet lo hi) = W.filter (· ∈ arcSet lo hi) := by
    ext x
    simp only [Finset.mem_filter]
    have := fact x
    tauto
  have e2 : Z.filter (· ∉ arcSet lo hi) = V.filter (· ∉ arcSet lo hi) := by
    ext x
    simp only [Finset.mem_filter]
    have := fact x
    tauto
  have e3 : (arcSet lo hi).filter (· ∉ V) = W.filter (· ∈ arcSet lo hi) := by
    ext x
    simp only [Finset.mem_filter]
    have := fact x
    tauto
  have e4 : (arcSet lo hi).filter (· ∈ V) = V.filter (· ∈ arcSet lo hi) := by
    ext x
    simp only [Finset.mem_filter]
    tauto
  have c1 : (Z.filter (· ∈ arcSet lo hi)).card + (Z.filter (· ∉ arcSet lo hi)).card = Z.card :=
    Finset.card_filter_add_card_filter_not _
  have c2 : (V.filter (· ∈ arcSet lo hi)).card + (V.filter (· ∉ arcSet lo hi)).card = V.card :=
    Finset.card_filter_add_card_filter_not _
  have c3 : ((arcSet lo hi).filter (· ∈ V)).card + ((arcSet lo hi).filter (· ∉ V)).card =
      (arcSet lo hi : Finset (Fin n)).card :=
    Finset.card_filter_add_card_filter_not _
  rw [e1, e2] at c1
  rw [e3, e4] at c3
  intro hZk
  omega

/-- Flipping all arcs but one arc of odd length (that is, agreeing with `W` exactly outside it) never gives a
`k`-set. -/
theorem card_ne_of_odd' {V W Z : Finset (Fin n)} (hd : Disjoint V W) (hW : W.card = k) {lo hi : ℕ}
    (hhi : hi ≤ n) (hodd : (hi - lo - 1) % 2 = 1) (hin : ∀ x : Fin n, lo < x.val → x.val < hi → x ∈ V ∪ W)
    (hZ : Z ⊆ V ∪ W) (hagr : ∀ x ∈ V ∪ W, ((x ∈ Z ↔ x ∈ V) ↔ x ∈ arcSet lo hi)) : Z.card ≠ k := by
  have hAc : (arcSet lo hi : Finset (Fin n)).card = hi - lo - 1 := card_arcSet hhi
  have fact : ∀ x : Fin n, (x ∈ V → x ∉ W) ∧ (x ∈ Z → x ∈ V ∨ x ∈ W) ∧
      (x ∈ arcSet lo hi → x ∈ V ∨ x ∈ W) ∧ ((x ∈ V ∨ x ∈ W) → ((x ∈ Z ↔ x ∈ V) ↔ x ∈ arcSet lo hi)) := by
    intro x
    refine ⟨fun h => Finset.disjoint_left.mp hd h, fun h => Finset.mem_union.mp (hZ h), fun h => ?_,
      fun h => hagr x (Finset.mem_union.mpr h)⟩
    rw [mem_arcSet] at h
    exact Finset.mem_union.mp (hin x h.1 h.2)
  have e1 : Z.filter (· ∈ arcSet lo hi) = V.filter (· ∈ arcSet lo hi) := by
    ext x
    simp only [Finset.mem_filter]
    have := fact x
    tauto
  have e2 : Z.filter (· ∉ arcSet lo hi) = W.filter (· ∉ arcSet lo hi) := by
    ext x
    simp only [Finset.mem_filter]
    have := fact x
    tauto
  have e3 : (arcSet lo hi).filter (· ∉ V) = W.filter (· ∈ arcSet lo hi) := by
    ext x
    simp only [Finset.mem_filter]
    have := fact x
    tauto
  have e4 : (arcSet lo hi).filter (· ∈ V) = V.filter (· ∈ arcSet lo hi) := by
    ext x
    simp only [Finset.mem_filter]
    tauto
  have c1 : (Z.filter (· ∈ arcSet lo hi)).card + (Z.filter (· ∉ arcSet lo hi)).card = Z.card :=
    Finset.card_filter_add_card_filter_not _
  have c2 : (W.filter (· ∈ arcSet lo hi)).card + (W.filter (· ∉ arcSet lo hi)).card = W.card :=
    Finset.card_filter_add_card_filter_not _
  have c3 : ((arcSet lo hi).filter (· ∈ V)).card + ((arcSet lo hi).filter (· ∉ V)).card =
      (arcSet lo hi : Finset (Fin n)).card :=
    Finset.card_filter_add_card_filter_not _
  rw [e1, e2] at c1
  rw [e3, e4] at c3
  intro hZk
  omega

/-- On an arc of even length inside `V ∪ W`, the sets `V` and `W` have the same number of elements: the involution
pairing the positions `lo + 1, lo + 2`, then `lo + 3, lo + 4`, ... swaps them. -/
theorem card_even_arc {V W : SGVert n k} {lo hi : ℕ} (hhi : hi ≤ n) (heven : (hi - lo - 1) % 2 = 0)
    (hin : ∀ x : Fin n, lo < x.val → x.val < hi → x ∈ V.1 ∪ W.1) :
    (V.1.filter (· ∈ arcSet lo hi)).card = (W.1.filter (· ∈ arcSet lo hi)).card := by
  let τ : Fin n → Fin n := fun x => if (x.val - lo) % 2 = 1 then cycSucc x else cycPred x
  have hval : ∀ x : Fin n, lo < x.val → x.val < hi →
      (τ x).val = if (x.val - lo) % 2 = 1 then x.val + 1 else x.val - 1 := by
    intro x h1 h2
    show (if (x.val - lo) % 2 = 1 then cycSucc x else cycPred x).val = _
    split_ifs with h
    · exact cycSucc_val_of_lt (by omega)
    · exact cycPred_val_of_pos (by omega)
  have harc : ∀ x : Fin n, lo < x.val → x.val < hi → lo < (τ x).val ∧ (τ x).val < hi := by
    intro x h1 h2
    rw [hval x h1 h2]
    split_ifs with h <;> omega
  have hinv : ∀ x : Fin n, lo < x.val → x.val < hi → τ (τ x) = x := by
    intro x h1 h2
    obtain ⟨h3, h4⟩ := harc x h1 h2
    apply Fin.ext
    rw [hval (τ x) h3 h4, hval x h1 h2]
    split_ifs <;> omega
  have hcons : ∀ x : Fin n, cycSucc x = τ x ∨ cycSucc (τ x) = x := by
    intro x
    show cycSucc x = (if (x.val - lo) % 2 = 1 then cycSucc x else cycPred x) ∨
      cycSucc (if (x.val - lo) % 2 = 1 then cycSucc x else cycPred x) = x
    split_ifs with h
    · exact Or.inl rfl
    · exact Or.inr (cycSucc_cycPred x)
  have hmap : ∀ S T : Finset (Fin n), CycIndep S → (∀ y, y ∈ V.1 ∪ W.1 → y ∉ S → y ∈ T) →
      ∀ x : Fin n, x ∈ S → lo < x.val → x.val < hi → τ x ∈ T := by
    intro S T hS hST x hx h1 h2
    obtain ⟨h3, h4⟩ := harc x h1 h2
    apply hST _ (hin _ h3 h4)
    rcases hcons x with e | e
    · rw [← e]
      exact hS x hx
    · intro hτ
      exact hS _ hτ (by rw [e]; exact hx)
  have hVW : ∀ y, y ∈ V.1 ∪ W.1 → y ∉ V.1 → y ∈ W.1 := by
    intro y hy hyV
    rcases Finset.mem_union.mp hy with h | h
    · exact absurd h hyV
    · exact h
  have hWV : ∀ y, y ∈ V.1 ∪ W.1 → y ∉ W.1 → y ∈ V.1 := by
    intro y hy hyW
    rcases Finset.mem_union.mp hy with h | h
    · exact h
    · exact absurd h hyW
  apply Finset.card_nbij' τ τ
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter, mem_arcSet] at hx ⊢
    exact ⟨hmap V.1 W.1 V.2.2 hVW x hx.1 hx.2.1 hx.2.2, harc x hx.2.1 hx.2.2⟩
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter, mem_arcSet] at hx ⊢
    exact ⟨hmap W.1 V.1 W.2.2 hWV x hx.1 hx.2.1 hx.2.2, harc x hx.2.1 hx.2.2⟩
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter, mem_arcSet] at hx
    exact hinv x hx.2.1 hx.2.2
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter, mem_arcSet] at hx
    exact hinv x hx.2.1 hx.2.2

/-- `flipL V W A` contains no two consecutive positions when the two neighbours of the arc `A` lie outside
`V ∪ W`. -/
theorem flipL_indep {V W : Finset (Fin n)} (hV : CycIndep V) (hW : CycIndep W) {lo hi : ℕ} (hhi : hi ≤ n)
    (hlo : ∀ x : Fin n, x.val = lo → x ∉ V ∪ W)
    (hhi' : ∀ x : Fin n, (x.val = hi ∨ (hi = n ∧ x.val = 0)) → x ∉ V ∪ W) :
    CycIndep (flipL V W (arcSet lo hi)) := by
  intro x hx hx'
  rw [mem_flipL, mem_arcSet] at hx hx'
  have hxn := x.isLt
  by_cases h : x.val + 1 < n
  · have hs : (cycSucc x).val = x.val + 1 := cycSucc_val_of_lt h
    rw [hs] at hx'
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hx' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact hV x h1 h3
    · exact hlo x (by omega) (Finset.mem_union_left _ h1)
    · exact hhi' (cycSucc x) (Or.inl (by omega)) (Finset.mem_union_left _ h3)
    · exact hW x h1 h3
  · have hs : (cycSucc x).val = 0 := cycSucc_val_of_eq (by omega)
    rw [hs] at hx'
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hx' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact hV x h1 h3
    · omega
    · exact hhi' (cycSucc x) (Or.inr ⟨by omega, hs⟩) (Finset.mem_union_left _ h3)
    · exact hW x h1 h3

/-- Flipping an arc of even length inside `V ∪ W` whose two neighbours lie outside `V ∪ W` gives a special
edge. -/
theorem flip_special {V W : SGVert n k} (hd : Disjoint V.1 W.1) {lo hi : ℕ} (hhi : hi ≤ n)
    (heven : (hi - lo - 1) % 2 = 0) (hin : ∀ x : Fin n, lo < x.val → x.val < hi → x ∈ V.1 ∪ W.1)
    (hlo : ∀ x : Fin n, x.val = lo → x ∉ V.1 ∪ W.1)
    (hhi' : ∀ x : Fin n, (x.val = hi ∨ (hi = n ∧ x.val = 0)) → x ∉ V.1 ∪ W.1) :
    IsSpecialPair k V.1 W.1 (flipL V.1 W.1 (arcSet lo hi)) (flipL W.1 V.1 (arcSet lo hi)) := by
  have hc := card_even_arc (V := V) (W := W) hhi heven hin
  have hlo' : ∀ x : Fin n, x.val = lo → x ∉ W.1 ∪ V.1 := fun x h => by
    rw [Finset.union_comm]
    exact hlo x h
  have hhi'' : ∀ x : Fin n, (x.val = hi ∨ (hi = n ∧ x.val = 0)) → x ∉ W.1 ∪ V.1 := fun x h => by
    rw [Finset.union_comm]
    exact hhi' x h
  refine ⟨?_, ?_, ?_, ?_, ?_, flipL_indep V.2.2 W.2.2 hhi hlo hhi', flipL_indep W.2.2 V.2.2 hhi hlo' hhi''⟩
  · intro x hx
    rw [mem_flipL] at hx
    rw [Finset.mem_union]
    rcases hx with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  · intro x hx
    rw [mem_flipL] at hx
    rw [Finset.mem_union]
    rcases hx with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inr h
    · exact Or.inl h
  · rw [Finset.disjoint_left]
    intro x h1 h2
    rw [mem_flipL] at h1 h2
    have h3 : x ∈ V.1 → x ∉ W.1 := fun h => Finset.disjoint_left.mp hd h
    tauto
  · rw [card_flipL, ← hc]
    have h1 : (V.1.filter (· ∈ arcSet lo hi)).card + (V.1.filter (· ∉ arcSet lo hi)).card = V.1.card :=
      Finset.card_filter_add_card_filter_not _
    rw [V.2.1] at h1
    omega
  · rw [card_flipL, hc]
    have h1 : (W.1.filter (· ∈ arcSet lo hi)).card + (W.1.filter (· ∉ arcSet lo hi)).card = W.1.card :=
      Finset.card_filter_add_card_filter_not _
    rw [W.2.1] at h1
    omega

/-! ### Special edges determined by their left end -/

theorem IsSpecialPair.symm {V W X Y : Finset (Fin n)} (h : IsSpecialPair k V W X Y) : IsSpecialPair k V W Y X :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2, h.2.2.2.2.2.1⟩

theorem vw_special {V W : SGVert n k} (hd : Disjoint V.1 W.1) : IsSpecialPair k V.1 W.1 V.1 W.1 :=
  ⟨Finset.subset_union_left, Finset.subset_union_right, hd, V.2.1, W.2.1, V.2.2, W.2.2⟩

theorem right_unique {V W : SGVert n k} (hd : Disjoint V.1 W.1) {X Y Y' : Finset (Fin n)}
    (h : IsSpecialPair k V.1 W.1 X Y) (h' : IsSpecialPair k V.1 W.1 X Y') : Y = Y' := by
  ext x
  rw [h.mem_right V.2.1 W.2.1 hd, h'.mem_right V.2.1 W.2.1 hd]

/-- A special edge `{X', Y'}` whose left end is `V`, `W`, `X` or `Y` is `{V, W}` or `{X, Y}` (in one of the two
orders). -/
theorem pair_of_left {V W : SGVert n k} (hd : Disjoint V.1 W.1) {X Y X' Y' : Finset (Fin n)}
    (hs : IsSpecialPair k V.1 W.1 X Y) (hs' : IsSpecialPair k V.1 W.1 X' Y')
    (h : X' = V.1 ∨ X' = W.1 ∨ X' = X ∨ X' = Y) :
    (X' = V.1 ∧ Y' = W.1) ∨ (X' = W.1 ∧ Y' = V.1) ∨ (X' = X ∧ Y' = Y) ∨ (X' = Y ∧ Y' = X) := by
  rcases h with h | h | h | h
  · subst h
    exact Or.inl ⟨rfl, (right_unique hd (vw_special hd) hs').symm⟩
  · subst h
    exact Or.inr (Or.inl ⟨rfl, (right_unique hd (vw_special hd).symm hs').symm⟩)
  · subst h
    exact Or.inr (Or.inr (Or.inl ⟨rfl, (right_unique hd hs hs').symm⟩))
  · subst h
    exact Or.inr (Or.inr (Or.inr ⟨rfl, (right_unique hd hs.symm hs').symm⟩))

end SGCrit
