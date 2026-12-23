import SGCrit.Arc6
import SGCrit.Lemma61

/-!
# Six-chromatic Schrijver graphs: the normalised setting (Section 6 of the note)

`Norm6` is the setting of the proof of Theorem 1.3 after a rotation: `n = 2k + 4`, `VW` is an interlacing edge of
`SG(n,k)`, and `D = Fin n \ (V ∪ W) = {0, a, b, c}` with `0 < a < b < c ≤ n - 2`. The four arcs `(0, a)`, `(a, b)`,
`(b, c)` and `(c, n)` (some of them may be empty) are the components of `C_n[V ∪ W]`.

For Booleans `g₀, g₁, g₂, g₃`, `flip g₀ g₁ g₂ g₃` agrees with `V` on the arcs `j` with `gⱼ = true` and with `W` on
the others; this is the note's `X_F` for the set `F` of arcs with `gⱼ = false`.
* `card_flip`: the size of `flip g` in terms of `vⱼ = |V ∩ Aⱼ|` and `wⱼ = |W ∩ Aⱼ|`.
* `flip_indep`, `flip_special`: `flip g` never contains two consecutive positions, so `{flip g, flip ¬g}` is a
  special edge as soon as `|flip g| = k`.
* `exists_flip`: every end of a special edge is some `flip g` (each special edge agrees with `V` or with `W` on
  each component).

The intersections of flipped sets, the exchange of `V` and `W` and the rotations are in `SGCrit.SixTools`.
-/

namespace SGCrit

variable {n k : ℕ}

/-- The normalised setting of the proof of Theorem 1.3. -/
structure Norm6 (n k : ℕ) where
  /-- One end. -/
  V : SGVert n k
  /-- The other end. -/
  W : SGVert n k
  hn : n = 2 * k + 4
  hk : 3 ≤ k
  hadj : (SG n k).Adj V W
  inter : Interlacing V.1 W.1
  /-- The second element of `D`. -/
  a : ℕ
  /-- The third element of `D`. -/
  b : ℕ
  /-- The fourth element of `D`. -/
  c : ℕ
  ha : 0 < a
  hab : a < b
  hbc : b < c
  hc : c + 2 ≤ n
  hD : ∀ x : Fin n, x ∉ V.1 ∪ W.1 ↔ (x.val = 0 ∨ x.val = a ∨ x.val = b ∨ x.val = c)

namespace Norm6

variable (N : Norm6 n k)

theorem hd : Disjoint N.V.1 N.W.1 := N.hadj.2

theorem mem_VW {x : Fin n} : x ∈ N.V.1 ∪ N.W.1 ↔ ¬ (x.val = 0 ∨ x.val = N.a ∨ x.val = N.b ∨ x.val = N.c) := by
  rw [← N.hD x, Classical.not_not]

theorem notD {x : Fin n} (h : x ∈ N.V.1 ∪ N.W.1) : x.val ≠ 0 ∧ x.val ≠ N.a ∧ x.val ≠ N.b ∧ x.val ≠ N.c := by
  have := N.mem_VW.mp h
  omega

theorem isD {x : Fin n} (h : x.val = 0 ∨ x.val = N.a ∨ x.val = N.b ∨ x.val = N.c) : x ∉ N.V.1 ∪ N.W.1 :=
  (N.hD x).mpr h

theorem in_of {x : Fin n} (h : ¬ (x.val = 0 ∨ x.val = N.a ∨ x.val = N.b ∨ x.val = N.c)) : x ∈ N.V.1 ∪ N.W.1 :=
  N.mem_VW.mpr h

theorem in0 : ∀ x : Fin n, 0 < x.val → x.val < N.a → x ∈ N.V.1 ∪ N.W.1 :=
  fun x h1 h2 => N.in_of (by have := N.hab; have := N.hbc; omega)

theorem in1 : ∀ x : Fin n, N.a < x.val → x.val < N.b → x ∈ N.V.1 ∪ N.W.1 :=
  fun x h1 h2 => N.in_of (by have := N.hbc; omega)

theorem in2 : ∀ x : Fin n, N.b < x.val → x.val < N.c → x ∈ N.V.1 ∪ N.W.1 :=
  fun x h1 h2 => N.in_of (by have := N.hab; have := N.ha; omega)

theorem in3 : ∀ x : Fin n, N.c < x.val → x.val < n → x ∈ N.V.1 ∪ N.W.1 :=
  fun x h1 h2 => N.in_of (by have := N.hab; have := N.hbc; have := N.ha; omega)

theorem n_ge (M : Norm6 n k) : 10 ≤ n := by
  have := M.hn
  have := M.hk
  omega

/-! ### The flipped sets -/

/-- The arc selector: `g₀` on `(0, a)`, `g₁` on `(a, b)`, `g₂` on `(b, c)`, `g₃` on `(c, n)`. -/
def sel (g₀ g₁ g₂ g₃ : Bool) (x : Fin n) : Bool :=
  if x.val < N.a then g₀ else if x.val < N.b then g₁ else if x.val < N.c then g₂ else g₃

/-- `flip g₀ g₁ g₂ g₃` agrees with `V` on the arcs `j` with `gⱼ = true` and with `W` on the others. -/
def flip (g₀ g₁ g₂ g₃ : Bool) : Finset (Fin n) :=
  (N.V.1 ∪ N.W.1).filter (fun x => (x ∈ N.V.1 ↔ N.sel g₀ g₁ g₂ g₃ x = true))

theorem mem_flip {g₀ g₁ g₂ g₃ : Bool} {x : Fin n} :
    x ∈ N.flip g₀ g₁ g₂ g₃ ↔ x ∈ N.V.1 ∪ N.W.1 ∧ (x ∈ N.V.1 ↔ N.sel g₀ g₁ g₂ g₃ x = true) := by
  simp only [flip, Finset.mem_filter]

theorem flip_sub (g₀ g₁ g₂ g₃ : Bool) : N.flip g₀ g₁ g₂ g₃ ⊆ N.V.1 ∪ N.W.1 := fun _ h => (N.mem_flip.mp h).1

theorem flip_true : N.flip true true true true = N.V.1 := by
  ext x
  rw [N.mem_flip]
  have hs : N.sel true true true true x = true := by unfold sel; split_ifs <;> rfl
  rw [hs]
  constructor
  · rintro ⟨-, h⟩
    exact h.mpr rfl
  · intro h
    exact ⟨Finset.mem_union_left _ h, fun _ => rfl, fun _ => h⟩

theorem flip_false : N.flip false false false false = N.W.1 := by
  ext x
  rw [N.mem_flip]
  have hs : N.sel false false false false x = false := by unfold sel; split_ifs <;> rfl
  rw [hs]
  constructor
  · rintro ⟨hx, h⟩
    rcases Finset.mem_union.mp hx with h' | h'
    · exact absurd (h.mp h') (by decide)
    · exact h'
  · intro h
    refine ⟨Finset.mem_union_right _ h, ?_⟩
    constructor
    · intro h'
      exact absurd h (Finset.disjoint_left.mp N.hd h')
    · intro h'
      exact absurd h' (by decide)

/-- The arcs. -/
def A0 : Finset (Fin n) := arcSet 0 N.a
/-- The arcs. -/
def A1 : Finset (Fin n) := arcSet N.a N.b
/-- The arcs. -/
def A2 : Finset (Fin n) := arcSet N.b N.c
/-- The arcs. -/
def A3 : Finset (Fin n) := arcSet N.c n

/-- A subset of `V ∪ W` is split by the four arcs. -/
theorem card4 (Z : Finset (Fin n)) (hZ : Z ⊆ N.V.1 ∪ N.W.1) :
    Z.card = (Z.filter (· ∈ N.A0)).card + (Z.filter (· ∈ N.A1)).card + (Z.filter (· ∈ N.A2)).card +
      (Z.filter (· ∈ N.A3)).card := by
  have hab := N.hab
  have hbc := N.hbc
  have s1 : (Z.filter (fun x : Fin n => x.val < N.a)).card + (Z.filter (fun x : Fin n => ¬ x.val < N.a)).card =
      Z.card := Finset.card_filter_add_card_filter_not _
  have s2 : ((Z.filter (fun x : Fin n => ¬ x.val < N.a)).filter (fun x : Fin n => x.val < N.b)).card +
      ((Z.filter (fun x : Fin n => ¬ x.val < N.a)).filter (fun x : Fin n => ¬ x.val < N.b)).card =
      (Z.filter (fun x : Fin n => ¬ x.val < N.a)).card := Finset.card_filter_add_card_filter_not _
  have s3 : (((Z.filter (fun x : Fin n => ¬ x.val < N.a)).filter (fun x : Fin n => ¬ x.val < N.b)).filter
      (fun x : Fin n => x.val < N.c)).card +
      (((Z.filter (fun x : Fin n => ¬ x.val < N.a)).filter (fun x : Fin n => ¬ x.val < N.b)).filter
      (fun x : Fin n => ¬ x.val < N.c)).card =
      ((Z.filter (fun x : Fin n => ¬ x.val < N.a)).filter (fun x : Fin n => ¬ x.val < N.b)).card :=
    Finset.card_filter_add_card_filter_not _
  have e0 : Z.filter (fun x : Fin n => x.val < N.a) = Z.filter (· ∈ N.A0) := by
    ext x
    simp only [Finset.mem_filter, A0, mem_arcSet]
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨hx, by have := N.notD (hZ hx); omega, h⟩
    · rintro ⟨hx, -, h⟩
      exact ⟨hx, h⟩
  have e1 : (Z.filter (fun x : Fin n => ¬ x.val < N.a)).filter (fun x : Fin n => x.val < N.b) =
      Z.filter (· ∈ N.A1) := by
    ext x
    simp only [Finset.mem_filter, A1, mem_arcSet]
    constructor
    · rintro ⟨⟨hx, h1⟩, h2⟩
      exact ⟨hx, by have := N.notD (hZ hx); omega, h2⟩
    · rintro ⟨hx, h1, h2⟩
      exact ⟨⟨hx, by omega⟩, h2⟩
  have e2 : ((Z.filter (fun x : Fin n => ¬ x.val < N.a)).filter (fun x : Fin n => ¬ x.val < N.b)).filter
      (fun x : Fin n => x.val < N.c) = Z.filter (· ∈ N.A2) := by
    ext x
    simp only [Finset.mem_filter, A2, mem_arcSet]
    constructor
    · rintro ⟨⟨⟨hx, h1⟩, h2⟩, h3⟩
      exact ⟨hx, by have := N.notD (hZ hx); omega, h3⟩
    · rintro ⟨hx, h1, h2⟩
      exact ⟨⟨⟨hx, by omega⟩, by omega⟩, h2⟩
  have e3 : ((Z.filter (fun x : Fin n => ¬ x.val < N.a)).filter (fun x : Fin n => ¬ x.val < N.b)).filter
      (fun x : Fin n => ¬ x.val < N.c) = Z.filter (· ∈ N.A3) := by
    ext x
    simp only [Finset.mem_filter, A3, mem_arcSet]
    constructor
    · rintro ⟨⟨⟨hx, h1⟩, h2⟩, h3⟩
      exact ⟨hx, by have := N.notD (hZ hx); omega, x.isLt⟩
    · rintro ⟨hx, h1, -⟩
      exact ⟨⟨⟨hx, by omega⟩, by omega⟩, by omega⟩
  rw [e2, e3] at s3
  rw [e1] at s2
  rw [e0] at s1
  omega

/-- The numbers `vⱼ = |V ∩ Aⱼ|` and `wⱼ = |W ∩ Aⱼ|`. -/
def v0 : ℕ := (N.V.1.filter (· ∈ N.A0)).card
/-- See `v0`. -/
def v1 : ℕ := (N.V.1.filter (· ∈ N.A1)).card
/-- See `v0`. -/
def v2 : ℕ := (N.V.1.filter (· ∈ N.A2)).card
/-- See `v0`. -/
def v3 : ℕ := (N.V.1.filter (· ∈ N.A3)).card
/-- See `v0`. -/
def w0 : ℕ := (N.W.1.filter (· ∈ N.A0)).card
/-- See `v0`. -/
def w1 : ℕ := (N.W.1.filter (· ∈ N.A1)).card
/-- See `v0`. -/
def w2 : ℕ := (N.W.1.filter (· ∈ N.A2)).card
/-- See `v0`. -/
def w3 : ℕ := (N.W.1.filter (· ∈ N.A3)).card

theorem card_V : N.v0 + N.v1 + N.v2 + N.v3 = k := by
  have h := N.card4 N.V.1 Finset.subset_union_left
  rw [N.V.2.1] at h
  exact h.symm

theorem card_W : N.w0 + N.w1 + N.w2 + N.w3 = k := by
  have h := N.card4 N.W.1 Finset.subset_union_right
  rw [N.W.2.1] at h
  exact h.symm

/-- On an arc, `flip g` agrees with `V` or with `W`. -/
theorem flip_filter {g₀ g₁ g₂ g₃ : Bool} {A : Finset (Fin n)} {g : Bool}
    (hA : ∀ x : Fin n, x ∈ A → x ∈ N.V.1 ∪ N.W.1 ∧ N.sel g₀ g₁ g₂ g₃ x = g) :
    (N.flip g₀ g₁ g₂ g₃).filter (· ∈ A) = if g then N.V.1.filter (· ∈ A) else N.W.1.filter (· ∈ A) := by
  ext x
  rw [Finset.mem_filter, N.mem_flip]
  constructor
  · rintro ⟨⟨hx, h⟩, hxA⟩
    rw [(hA x hxA).2] at h
    cases g
    · rw [ite_eq_right (by decide)]
      refine Finset.mem_filter.mpr ⟨?_, hxA⟩
      rcases Finset.mem_union.mp hx with h' | h'
      · exact absurd (h.mp h') (by decide)
      · exact h'
    · rw [ite_eq_left rfl]
      exact Finset.mem_filter.mpr ⟨h.mpr rfl, hxA⟩
  · intro h
    have hxA : x ∈ A := by
      cases g
      · rw [ite_eq_right (by decide)] at h
        exact (Finset.mem_filter.mp h).2
      · rw [ite_eq_left rfl] at h
        exact (Finset.mem_filter.mp h).2
    refine ⟨⟨(hA x hxA).1, ?_⟩, hxA⟩
    rw [(hA x hxA).2]
    cases g
    · rw [ite_eq_right (by decide)] at h
      have hxW := (Finset.mem_filter.mp h).1
      constructor
      · intro hxV
        exact absurd hxW (Finset.disjoint_left.mp N.hd hxV)
      · intro h'
        exact absurd h' (by decide)
    · rw [ite_eq_left rfl] at h
      exact ⟨fun _ => rfl, fun _ => (Finset.mem_filter.mp h).1⟩

theorem sel_A0 {g₀ g₁ g₂ g₃ : Bool} : ∀ x : Fin n, x ∈ N.A0 → x ∈ N.V.1 ∪ N.W.1 ∧ N.sel g₀ g₁ g₂ g₃ x = g₀ := by
  intro x hx
  rw [A0, mem_arcSet] at hx
  refine ⟨N.in0 x hx.1 hx.2, ?_⟩
  unfold sel
  rw [ite_eq_left hx.2]

theorem sel_A1 {g₀ g₁ g₂ g₃ : Bool} : ∀ x : Fin n, x ∈ N.A1 → x ∈ N.V.1 ∪ N.W.1 ∧ N.sel g₀ g₁ g₂ g₃ x = g₁ := by
  intro x hx
  rw [A1, mem_arcSet] at hx
  refine ⟨N.in1 x hx.1 hx.2, ?_⟩
  unfold sel
  rw [ite_eq_right (by omega), ite_eq_left hx.2]

theorem sel_A2 {g₀ g₁ g₂ g₃ : Bool} : ∀ x : Fin n, x ∈ N.A2 → x ∈ N.V.1 ∪ N.W.1 ∧ N.sel g₀ g₁ g₂ g₃ x = g₂ := by
  intro x hx
  rw [A2, mem_arcSet] at hx
  have := N.hab
  refine ⟨N.in2 x hx.1 hx.2, ?_⟩
  unfold sel
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hx.2]

theorem sel_A3 {g₀ g₁ g₂ g₃ : Bool} : ∀ x : Fin n, x ∈ N.A3 → x ∈ N.V.1 ∪ N.W.1 ∧ N.sel g₀ g₁ g₂ g₃ x = g₃ := by
  intro x hx
  rw [A3, mem_arcSet] at hx
  have := N.hab
  have := N.hbc
  refine ⟨N.in3 x hx.1 hx.2, ?_⟩
  unfold sel
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The size of `flip g`. -/
theorem card_flip (g₀ g₁ g₂ g₃ : Bool) : (N.flip g₀ g₁ g₂ g₃).card =
    (if g₀ then N.v0 else N.w0) + (if g₁ then N.v1 else N.w1) + (if g₂ then N.v2 else N.w2) +
      (if g₃ then N.v3 else N.w3) := by
  rw [N.card4 _ (N.flip_sub _ _ _ _), N.flip_filter N.sel_A0, N.flip_filter N.sel_A1, N.flip_filter N.sel_A2,
    N.flip_filter N.sel_A3]
  cases g₀ <;> cases g₁ <;> cases g₂ <;> cases g₃ <;> rfl

/-- Of two consecutive positions in `V ∪ W`, both lie in the same arc. -/
theorem sel_succ {g₀ g₁ g₂ g₃ : Bool} {x : Fin n} (hx : x ∈ N.V.1 ∪ N.W.1) (hx' : cycSucc x ∈ N.V.1 ∪ N.W.1) :
    N.sel g₀ g₁ g₂ g₃ (cycSucc x) = N.sel g₀ g₁ g₂ g₃ x := by
  have h1 := N.notD hx
  have h2 := N.notD hx'
  have hxn := x.isLt
  have hs : (cycSucc x).val = x.val + 1 := by
    by_cases h : x.val + 1 < n
    · exact cycSucc_val_of_lt h
    · exact absurd (cycSucc_val_of_eq (by omega)) h2.1
  unfold sel
  rw [hs]
  have hab := N.hab
  have hbc := N.hbc
  by_cases c1 : x.val < N.a
  · rw [ite_eq_left c1, ite_eq_left (by omega)]
  · rw [ite_eq_right c1, ite_eq_right (by omega)]
    by_cases c2 : x.val < N.b
    · rw [ite_eq_left c2, ite_eq_left (by omega)]
    · rw [ite_eq_right c2, ite_eq_right (by omega)]
      by_cases c3 : x.val < N.c
      · rw [ite_eq_left c3, ite_eq_left (by omega)]
      · rw [ite_eq_right c3, ite_eq_right (by omega)]

/-- `flip g` contains no two consecutive positions. -/
theorem flip_indep (g₀ g₁ g₂ g₃ : Bool) : CycIndep (N.flip g₀ g₁ g₂ g₃) := by
  intro x hx hx'
  rw [N.mem_flip] at hx hx'
  rw [N.sel_succ hx.1 hx'.1] at hx'
  have e := succ_mem_V_iff (V := N.V) (W := N.W) hx.1 hx'.1
  have h1 := hx.2
  have h2 := hx'.2
  tauto

/-- `flip g` and `flip ¬g` partition `V ∪ W`. -/
theorem flip_compl (g₀ g₁ g₂ g₃ : Bool) {x : Fin n} :
    x ∈ N.flip (!g₀) (!g₁) (!g₂) (!g₃) ↔ x ∈ N.V.1 ∪ N.W.1 ∧ x ∉ N.flip g₀ g₁ g₂ g₃ := by
  rw [N.mem_flip, N.mem_flip]
  have hs : N.sel (!g₀) (!g₁) (!g₂) (!g₃) x = !(N.sel g₀ g₁ g₂ g₃ x) := by
    unfold sel
    split_ifs <;> rfl
  rw [hs]
  rcases Bool.eq_false_or_eq_true (N.sel g₀ g₁ g₂ g₃ x) with h | h <;> rw [h] <;> simp <;> tauto

/-- If `|flip g| = k`, then `{flip g, flip ¬g}` is a special edge. -/
theorem flip_special {g₀ g₁ g₂ g₃ : Bool} (h : (N.flip g₀ g₁ g₂ g₃).card = k) :
    IsSpecialPair k N.V.1 N.W.1 (N.flip g₀ g₁ g₂ g₃) (N.flip (!g₀) (!g₁) (!g₂) (!g₃)) := by
  have hdisj : Disjoint (N.flip g₀ g₁ g₂ g₃) (N.flip (!g₀) (!g₁) (!g₂) (!g₃)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact ((N.flip_compl g₀ g₁ g₂ g₃).mp h2).2 h1
  have hU : N.flip g₀ g₁ g₂ g₃ ∪ N.flip (!g₀) (!g₁) (!g₂) (!g₃) = N.V.1 ∪ N.W.1 := by
    ext x
    rw [Finset.mem_union, N.flip_compl]
    constructor
    · rintro (h | h)
      · exact N.flip_sub _ _ _ _ h
      · exact h.1
    · intro hx
      by_cases h' : x ∈ N.flip g₀ g₁ g₂ g₃
      · exact Or.inl h'
      · exact Or.inr ⟨hx, h'⟩
  have hc : (N.flip (!g₀) (!g₁) (!g₂) (!g₃)).card = k := by
    have h1 := Finset.card_union_of_disjoint hdisj
    rw [hU, Finset.card_union_of_disjoint N.hd, N.V.2.1, N.W.2.1, h] at h1
    omega
  exact ⟨N.flip_sub _ _ _ _, N.flip_sub _ _ _ _, hdisj, h, hc, N.flip_indep _ _ _ _, N.flip_indep _ _ _ _⟩

/-- Every end of a special edge is some `flip g`. -/
theorem exists_flip {X' Y' : Finset (Fin n)} (hs : IsSpecialPair k N.V.1 N.W.1 X' Y') :
    ∃ g₀ g₁ g₂ g₃ : Bool, X' = N.flip g₀ g₁ g₂ g₃ := by
  classical
  have hab := N.hab
  have hbc := N.hbc
  have hc := N.hc
  let f0 : Fin n := ⟨1, by omega⟩
  let f1 : Fin n := ⟨N.a + 1, by omega⟩
  let f2 : Fin n := ⟨N.b + 1, by omega⟩
  let f3 : Fin n := ⟨N.c + 1, by omega⟩
  have c0 := agr_arc N.hd hs (lo := 0) (hi := N.a) N.in0 f0 rfl
  have c1 := agr_arc N.hd hs (lo := N.a) (hi := N.b) N.in1 f1 rfl
  have c2 := agr_arc N.hd hs (lo := N.b) (hi := N.c) N.in2 f2 rfl
  have c3 := agr_arc N.hd hs (lo := N.c) (hi := n) N.in3 f3 rfl
  refine ⟨decide (f0 ∈ X' ↔ f0 ∈ N.V.1), decide (f1 ∈ X' ↔ f1 ∈ N.V.1), decide (f2 ∈ X' ↔ f2 ∈ N.V.1),
    decide (f3 ∈ X' ↔ f3 ∈ N.V.1), ?_⟩
  ext x
  rw [N.mem_flip]
  by_cases hx : x ∈ N.V.1 ∪ N.W.1
  · have hxD := N.notD hx
    have hxn := x.isLt
    have key : (x ∈ X' ↔ x ∈ N.V.1) ↔ N.sel (decide (f0 ∈ X' ↔ f0 ∈ N.V.1)) (decide (f1 ∈ X' ↔ f1 ∈ N.V.1))
        (decide (f2 ∈ X' ↔ f2 ∈ N.V.1)) (decide (f3 ∈ X' ↔ f3 ∈ N.V.1)) x = true := by
      unfold sel
      split_ifs with h1 h2 h3
      · rw [decide_eq_true_iff]
        exact c0 x (by omega) h1
      · rw [decide_eq_true_iff]
        exact c1 x (by omega) h2
      · rw [decide_eq_true_iff]
        exact c2 x (by omega) h3
      · rw [decide_eq_true_iff]
        exact c3 x (by omega) hxn
    constructor
    · intro hxX
      refine ⟨hx, ?_⟩
      rw [← key]
      tauto
    · rintro ⟨-, h⟩
      rw [← key] at h
      tauto
  · exact ⟨fun h => absurd (hs.1 h) hx, fun h => absurd h.1 hx⟩

end Norm6

end SGCrit
