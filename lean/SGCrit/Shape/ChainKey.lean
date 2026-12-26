import SGCrit.Shape.Word

/-!
# A long run after the long component: special edges, chain vertices and blocked colours

Theorem 4.4 of the note (version 8). Positions are `0, …, n - 1`. Let `VW` be an edge of `SG(n,k)`, `d = n - 2k` and `D = [n] \ (V ∪ W)`,
in the normal form `CEdge`: the positions `0, …, t - 1` lie in `V ∪ W` and `t - 1 ∈ V`, where `t ≥ d + 2`; the positions
`t, …, t + r - 1` lie in `D`; the position `t + r` (if there is one) lies in `W`.

* `FlipAt V W k t X Y q`: `{X, Y}` is a special edge, `X` agrees with `V` on the first `t` positions, and `q` is the first position in
  `V ∪ W` where `X` agrees with `W`; so `q` is the first element of the first flipped component `Q_e`. The hypothesis `CEdge.single` says
  that `q = t + r`, or that the run of `D` just before `q` has length one (`q - 2 ∈ V ∪ W`).
* `CEdge.S Y j`: the chain vertex `S_j`, which arises from `Y` by exchanging `t - 2, t - 4, …` for `t - 1, t - 3, …` (`j` exchanges).
* `CEdge.Col Z c`: the special vertex `Z` gets the colour `c ∈ D`: `Z_e` gets `c_e = q - 1` if the run before `q` has length one (types A
  and B), and `S_j` gets `t + j` for `0 ≤ j < r` if `q = t + r` and `r ≥ 2`.
* `CEdge.Stuck U`: `U` is a vertex that meets `D`, and every element of `U ∩ D` is blocked, that is, it is the colour of a special vertex
  disjoint from `U`. `no_typeA` and `no_typeB` are Cases A and B of Lemma 4.5: then all these colours are chain colours. -/

namespace SGCrit.Shape

variable {n k : ℕ}

theorem not_mem_succ {U : Finset (Fin n)} (hU : CycIndep U) {x y : Fin n} (hxy : x.val + 1 = y.val) (hx : x ∈ U) : y ∉ U := by
  have hy := y.isLt
  have h : cycSucc x = y := Fin.ext (by rw [cycSucc_val_of_lt (by omega)]; exact hxy)
  rw [← h]
  exact hU x hx

/-- Two disjoint independent sets that cover the first `t` positions alternate there. -/
theorem alternate {X Y : Finset (Fin n)} (hX : CycIndep X) (hY : CycIndep Y) (hd : ∀ x ∈ X, x ∉ Y) {t : ℕ} (htn : t ≤ n)
    (hcov : ∀ x : Fin n, x.val < t → x ∈ X ∨ x ∈ Y) (hlast : ∀ x : Fin n, x.val + 1 = t → x ∈ X) :
    ∀ x : Fin n, x.val < t → (x ∈ X ↔ (t - 1 - x.val) % 2 = 0) ∧ (x ∈ Y ↔ (t - 1 - x.val) % 2 = 1) := by
  suffices h : ∀ m : ℕ, ∀ x : Fin n, x.val + m + 1 = t → (x ∈ X ↔ m % 2 = 0) ∧ (x ∈ Y ↔ m % 2 = 1) by
    intro x hx
    exact h (t - 1 - x.val) x (by omega)
  intro m
  induction m with
  | zero =>
    intro x hx
    have h1 := hlast x (by omega)
    exact ⟨⟨fun _ => rfl, fun _ => h1⟩, ⟨fun h2 => absurd h2 (hd x h1), fun h2 => absurd h2 (by omega)⟩⟩
  | succ m ih =>
    intro x hx
    obtain ⟨y, hy⟩ : ∃ y : Fin n, x.val + 1 = y.val := ⟨⟨x.val + 1, by omega⟩, rfl⟩
    obtain ⟨h1, h2⟩ := ih y (by omega)
    rcases hcov x (by omega) with hx1 | hx1
    · have h4 : ¬ m % 2 = 0 := fun h => not_mem_succ hX hy hx1 (h1.mpr h)
      exact ⟨⟨fun _ => by omega, fun _ => hx1⟩, ⟨fun h5 => absurd h5 (hd x hx1), fun h5 => absurd h5 (by omega)⟩⟩
    · have h4 : ¬ m % 2 = 1 := fun h => not_mem_succ hY hy hx1 (h2.mpr h)
      exact ⟨⟨fun h5 => absurd hx1 (hd x h5), fun h5 => absurd h5 (by omega)⟩, ⟨fun _ => by omega, fun _ => hx1⟩⟩

/-- `{X, Y}` is a special edge (two disjoint vertices with union `V ∪ W`), `X` agrees with `V` on the first `t` positions, and `q` is the
first position in `V ∪ W` where `X` agrees with `W`. -/
structure FlipAt (V W : Finset (Fin n)) (k t : ℕ) (X Y : Finset (Fin n)) (q : Fin n) : Prop where
  subX : ∀ x ∈ X, x ∈ V ∨ x ∈ W
  compl : ∀ x, x ∈ Y ↔ (x ∈ V ∨ x ∈ W) ∧ x ∉ X
  cardX : X.card = k
  cardY : Y.card = k
  indX : CycIndep X
  indY : CycIndep Y
  agr : ∀ x : Fin n, x.val < t → (x ∈ X ↔ x ∈ V)
  mem : q ∈ V ∨ q ∈ W
  at_q : q ∈ X ↔ q ∈ W
  before : ∀ x : Fin n, x.val < q.val → (x ∈ X ↔ x ∈ V)

/-- The normal form of an edge as in Theorem 4.4; see the header of this file. -/
structure CEdge (n k : ℕ) where
  V : Finset (Fin n)
  W : Finset (Fin n)
  t : ℕ
  r : ℕ
  indV : CycIndep V
  indW : CycIndep W
  cardV : V.card = k
  cardW : W.card = k
  dis : ∀ x ∈ V, x ∉ W
  long : n - 2 * k + 2 ≤ t
  tr : t + r ≤ n
  pV : ∀ x : Fin n, x.val < t → (x ∈ V ↔ (t - 1 - x.val) % 2 = 0)
  pW : ∀ x : Fin n, x.val < t → (x ∈ W ↔ (t - 1 - x.val) % 2 = 1)
  run : ∀ x : Fin n, t ≤ x.val → x.val < t + r → ¬ (x ∈ V ∨ x ∈ W)
  next : ∀ x : Fin n, x.val = t + r → x ∈ W
  /-- Across a run of `D` of length one, the ends change between `V` and `W`. Interlacing is used only for this field and for `next`. -/
  alt : ∀ a c b : Fin n, a.val + 1 = c.val → c.val + 1 = b.val → (a ∈ V ∨ a ∈ W) → ¬ (c ∈ V ∨ c ∈ W) → (b ∈ V ∨ b ∈ W) →
    (b ∈ V ↔ a ∈ W)
  single : ∀ (X Y : Finset (Fin n)) (q : Fin n), FlipAt V W k t X Y q →
    q.val = t + r ∨ ∃ a : Fin n, a.val + 2 = q.val ∧ (a ∈ V ∨ a ∈ W)
  /-- If the first flipped component of some special edge starts at `t + r`, then `t ≥ 2r`. -/
  room : (∃ (X Y : Finset (Fin n)) (q : Fin n), FlipAt V W k t X Y q ∧ q.val = t + r) → 2 * r ≤ t

namespace CEdge

variable (E : CEdge n k)

/-- `x` lies in `V ∪ W`. -/
abbrev InVW (x : Fin n) : Prop := x ∈ E.V ∨ x ∈ E.W

/-- `FlipAt` for the edge `E`. -/
abbrev Fl (X Y : Finset (Fin n)) (q : Fin n) : Prop := FlipAt E.V E.W k E.t X Y q

theorem t2 : 2 ≤ E.t := by
  have := E.long
  omega

theorem tn : E.t ≤ n := by
  have := E.tr
  omega

theorem lt_T {x : Fin n} (h : x.val < E.t) : E.InVW x := by
  rcases Nat.mod_two_eq_zero_or_one (E.t - 1 - x.val) with h1 | h1
  · exact Or.inl ((E.pV x h).mpr h1)
  · exact Or.inr ((E.pW x h).mpr h1)

theorem D_ge {x : Fin n} (h : ¬ E.InVW x) : E.t ≤ x.val := by
  by_contra h1
  exact h (E.lt_T (by omega))

/-! ### Special edges -/

variable {E}

theorem flip_ge {X Y : Finset (Fin n)} {q : Fin n} (h : E.Fl X Y q) : E.t + E.r ≤ q.val := by
  by_contra h1
  by_cases h2 : q.val < E.t
  · have h3 := h.agr q h2
    rcases h.mem with h4 | h4
    · exact E.dis q h4 (h.at_q.mp (h3.mpr h4))
    · exact E.dis q (h3.mp (h.at_q.mpr h4)) h4
  · exact E.run q (by omega) (by omega) h.mem

/-- The position before `q` lies in `D`. -/
theorem flip_pred {X Y : Finset (Fin n)} {q : Fin n} (h : E.Fl X Y q) {c : Fin n} (hc : c.val + 1 = q.val) : ¬ E.InVW c := by
  intro hcT
  have hb := h.before c (by omega)
  rcases h.mem with hq | hq
  · have h2 : q ∈ Y := (h.compl q).mpr ⟨h.mem, fun h1 => E.dis q hq (h.at_q.mp h1)⟩
    have h4 : c ∈ X := by
      by_contra h5
      exact not_mem_succ h.indY hc ((h.compl c).mpr ⟨hcT, h5⟩) h2
    exact not_mem_succ E.indV hc (hb.mp h4) hq
  · have h1 : q ∈ X := h.at_q.mpr hq
    have h4 : c ∈ E.W := hcT.resolve_left (fun h5 => not_mem_succ h.indX hc (hb.mpr h5) h1)
    exact not_mem_succ E.indW hc h4 hq

theorem flip_X_iff {X Y : Finset (Fin n)} {q : Fin n} (h : E.Fl X Y q) (x : Fin n) : x ∈ X ↔ E.InVW x ∧ x ∉ Y := by
  constructor
  · intro hx
    exact ⟨h.subX x hx, fun hy => ((h.compl x).mp hy).2 hx⟩
  · rintro ⟨h1, h2⟩
    by_contra h3
    exact h2 ((h.compl x).mpr ⟨h1, h3⟩)

theorem Y_low {X Y : Finset (Fin n)} {q : Fin n} (h : E.Fl X Y q) {x : Fin n} (hx : x.val < E.t) : x ∈ Y ↔ x ∈ E.W := by
  rw [h.compl, h.agr x hx]
  constructor
  · rintro ⟨h1, h2⟩
    exact h1.resolve_left h2
  · intro h1
    exact ⟨Or.inr h1, fun h2 => E.dis x h2 h1⟩

theorem q_unique {X Y Y' : Finset (Fin n)} {q q' : Fin n} (h : E.Fl X Y q) (h' : E.Fl X Y' q') : q = q' := by
  have key : ∀ {Y Y' : Finset (Fin n)} {q q' : Fin n}, E.Fl X Y q → E.Fl X Y' q' → ¬ q.val < q'.val := by
    intro Y Y' q q' h h' hlt
    have h1 := h'.before q hlt
    rcases h.mem with h2 | h2
    · exact E.dis q h2 (h.at_q.mp (h1.mpr h2))
    · exact E.dis q (h1.mp (h.at_q.mpr h2)) h2
  apply Fin.ext
  have h1 := key h h'
  have h2 := key h' h
  omega

/-- If the run before `q` has length one and `r ≥ 2`, then the colour `q - 1` lies behind the positions `t, …, t + r`. -/
theorem typed_ge {X Y : Finset (Fin n)} {q a c : Fin n} (h : E.Fl X Y q) (ha : a.val + 2 = q.val) (haT : E.InVW a)
    (hc : c.val + 1 = q.val) (hr : 2 ≤ E.r) : E.t + E.r + 1 ≤ c.val := by
  have h1 := flip_ge h
  by_contra h2
  exact E.run a (by omega) (by omega) haT

/-! ### The chain vertices -/

variable (E) in
/-- The chain vertex `S_j`: it agrees with `W` on the positions below `t - 2j`, with `V` on `t - 2j, …, t - 1`, and with `Y` behind. -/
def S (Y : Finset (Fin n)) (j : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x => (x.val + 2 * j < E.t ∧ x ∈ E.W) ∨ (x.val < E.t ∧ E.t ≤ x.val + 2 * j ∧ x ∈ E.V) ∨ (E.t ≤ x.val ∧ x ∈ Y))

theorem mem_S {Y : Finset (Fin n)} {j : ℕ} {x : Fin n} : x ∈ E.S Y j ↔
    (x.val + 2 * j < E.t ∧ x ∈ E.W) ∨ (x.val < E.t ∧ E.t ≤ x.val + 2 * j ∧ x ∈ E.V) ∨ (E.t ≤ x.val ∧ x ∈ Y) := by
  unfold S
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ x, h⟩⟩

theorem mem_S_lt {Y : Finset (Fin n)} {j : ℕ} {x : Fin n} (hx : x.val < E.t) : x ∈ E.S Y j ↔
    (x.val + 2 * j < E.t ∧ (E.t - 1 - x.val) % 2 = 1) ∨ (E.t ≤ x.val + 2 * j ∧ (E.t - 1 - x.val) % 2 = 0) := by
  rw [mem_S, E.pV x hx, E.pW x hx]
  constructor
  · rintro (h | ⟨_, h1, h2⟩ | ⟨h1, _⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2⟩
    · omega
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨hx, h1, h2⟩)

theorem mem_S_ge {Y : Finset (Fin n)} {j : ℕ} {x : Fin n} (hx : E.t ≤ x.val) : x ∈ E.S Y j ↔ x ∈ Y := by
  rw [mem_S]
  constructor
  · rintro (⟨h1, _⟩ | ⟨h1, _, _⟩ | ⟨_, h1⟩)
    · omega
    · omega
    · exact h1
  · intro h
    exact Or.inr (Or.inr ⟨hx, h⟩)

theorem S_sub {X Y : Finset (Fin n)} {q : Fin n} (h : E.Fl X Y q) {j : ℕ} {x : Fin n} (hx : x ∈ E.S Y j) : E.InVW x := by
  rcases mem_S.mp hx with h1 | h1 | h1
  · exact Or.inr h1.2
  · exact Or.inl h1.2.2
  · exact ((h.compl x).mp h1.2).1

theorem S_zero {X Y : Finset (Fin n)} {q : Fin n} (h : E.Fl X Y q) : E.S Y 0 = Y := by
  ext x
  by_cases hx : x.val < E.t
  · rw [mem_S_lt hx, Y_low h hx, E.pW x hx]
    omega
  · exact mem_S_ge (by omega)

/-- Every chain vertex has `k` elements. -/
theorem card_S {X Y : Finset (Fin n)} {q : Fin n} (h : E.Fl X Y q) : ∀ j, 2 * j ≤ E.t → (E.S Y j).card = k := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [S_zero h]
    exact h.cardY
  | succ j ih =>
    intro hj
    have htn := E.tn
    obtain ⟨p, hp⟩ : ∃ p : Fin n, p.val + 2 * j + 2 = E.t :=
      ⟨⟨E.t - 2 * j - 2, by omega⟩, by show E.t - 2 * j - 2 + 2 * j + 2 = E.t; omega⟩
    obtain ⟨p', hp'⟩ : ∃ p' : Fin n, p'.val + 2 * j + 1 = E.t :=
      ⟨⟨E.t - 2 * j - 1, by omega⟩, by show E.t - 2 * j - 1 + 2 * j + 1 = E.t; omega⟩
    have hpS : p ∈ E.S Y j := (mem_S_lt (by omega)).mpr (by omega)
    have hpS' : p' ∉ E.S Y j := fun h1 => by
      have h2 := (mem_S_lt (by omega)).mp h1
      omega
    have hS : E.S Y (j + 1) = insert p' ((E.S Y j).erase p) := by
      ext x
      have e1 : x = p' ↔ x.val = p'.val := Fin.ext_iff
      have e2 : x = p ↔ x.val = p.val := Fin.ext_iff
      rw [Finset.mem_insert, Finset.mem_erase, Ne, e1, e2]
      by_cases hx : x.val < E.t
      · rw [mem_S_lt hx, mem_S_lt hx]
        omega
      · rw [mem_S_ge (by omega), mem_S_ge (by omega)]
        constructor
        · intro h1
          exact Or.inr ⟨by omega, h1⟩
        · rintro (h1 | h1)
          · omega
          · exact h1.2
    have h1 := ih (by omega)
    have h2 : 0 < (E.S Y j).card := Finset.card_pos.mpr ⟨p, hpS⟩
    rw [hS, Finset.card_insert_of_notMem (fun h3 => hpS' (Finset.mem_of_mem_erase h3)), Finset.card_erase_of_mem hpS]
    omega

/-! ### The colours of special vertices -/

variable (E) in
/-- The special vertex `Z` gets the colour `c ∈ D`; see the header of this file. -/
inductive Col : Finset (Fin n) → Fin n → Prop
  | A {X Y : Finset (Fin n)} {q a c : Fin n} (h : E.Fl X Y q) (ha : a.val + 2 = q.val) (haT : E.InVW a) (hc : c.val + 1 = q.val)
      (hq : q ∈ E.V) : Col X c
  | B {X Y : Finset (Fin n)} {q a c : Fin n} (h : E.Fl X Y q) (ha : a.val + 2 = q.val) (haT : E.InVW a) (hc : c.val + 1 = q.val)
      (hq : q ∈ E.W) : Col Y c
  | C {X Y : Finset (Fin n)} {q c : Fin n} {j : ℕ} (h : E.Fl X Y q) (hq : q.val = E.t + E.r) (hr : 2 ≤ E.r) (hj : j < E.r)
      (hc : c.val = E.t + j) : Col (E.S Y j) c

theorem Col_D {Z : Finset (Fin n)} {c : Fin n} (h : E.Col Z c) : ¬ E.InVW c := by
  cases h with
  | A h _ _ hc _ => exact flip_pred h hc
  | B h _ _ hc _ => exact flip_pred h hc
  | C h _ _ hj hc => exact E.run c (by omega) (by omega)

theorem Col_sub {Z : Finset (Fin n)} {c : Fin n} (h : E.Col Z c) : ∀ x ∈ Z, E.InVW x := by
  cases h with
  | A h _ _ _ _ => exact h.subX
  | B h _ _ _ _ => exact fun x hx => ((h.compl x).mp hx).1
  | C h _ _ _ _ => exact fun x hx => S_sub h hx

/-! ### Counting -/

variable (E) in
include E in
/-- Every vertex meets the first `t` positions. -/
theorem meets {U : Finset (Fin n)} (hU : CycIndep U) (hUk : U.card = k) : ∃ x ∈ U, x.val < E.t := by
  by_contra hcon
  have hlong := E.long
  have htn := E.tn
  have ht2 := E.t2
  have hge : ∀ x ∈ U, E.t ≤ x.val := fun x hx => by
    by_contra h
    exact hcon ⟨x, hx, by omega⟩
  have hk : 0 < k := by
    rw [← E.cardV]
    exact Finset.card_pos.mpr ⟨⟨E.t - 1, by omega⟩, (E.pV _ (by show E.t - 1 < E.t; omega)).mpr
      (by show (E.t - 1 - (E.t - 1)) % 2 = 0; omega)⟩
  have h2k : 2 * k ≤ n := by
    have h1 := Finset.card_le_univ (E.V ∪ E.W)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr E.dis), E.cardV, E.cardW, Fintype.card_fin] at h1
    omega
  have hle : U.card ≤ (Finset.range (k - 1)).card := by
    refine Finset.card_le_card_of_injOn (fun x => (x.val - E.t) / 2) ?_ ?_
    · intro x hx
      have h1 := hge x hx
      have h2 := x.isLt
      show (x.val - E.t) / 2 ∈ ((Finset.range (k - 1) : Finset ℕ) : Set ℕ)
      rw [Finset.mem_coe, Finset.mem_range]
      omega
    · intro x hx y hy hxy
      have hxy' : (x.val - E.t) / 2 = (y.val - E.t) / 2 := hxy
      have h1 := hge x hx
      have h2 := hge y hy
      have hx' : x ∈ U := hx
      have hy' : y ∈ U := hy
      have h3 : ¬ x.val + 1 = y.val := fun h => not_mem_succ hU h hx' hy'
      have h4 : ¬ y.val + 1 = x.val := fun h => not_mem_succ hU h hy' hx'
      apply Fin.ext
      omega
  rw [hUk, Finset.card_range] at hle
  omega

/-- If `T ⊆ V ∪ W` has `k` elements and contains `U \ D`, then `T \ U` has as many elements as `U ∩ D`. -/
theorem card_sdiff_eq {U T : Finset (Fin n)} (hUk : U.card = k) (hTk : T.card = k) (hT : ∀ x ∈ T, E.InVW x)
    (hUT : ∀ x ∈ U, E.InVW x → x ∈ T) : (T \ U).card = (U.filter (fun x => ¬ E.InVW x)).card := by
  have h1 := Finset.card_sdiff_add_card_inter T U
  have h2 := Finset.card_filter_add_card_filter_not (s := U) (fun x => E.InVW x)
  have h3 : U.filter (fun x => E.InVW x) = T ∩ U := by
    ext x
    rw [Finset.mem_filter, Finset.mem_inter]
    exact ⟨fun h => ⟨hUT x h.1 h.2, h.1⟩, fun h => ⟨h.2, hT x h.1⟩⟩
  rw [h3] at h2
  omega

/-- There is no injective map from `U ∩ D` into `T \ U` that misses an element of `T \ U`. -/
theorem count_contra {U T : Finset (Fin n)} (hUk : U.card = k) (hTk : T.card = k) (hT : ∀ x ∈ T, E.InVW x)
    (hUT : ∀ x ∈ U, E.InVW x → x ∈ T) (φ : Fin n → ℕ)
    (h1 : ∀ c ∈ U, ¬ E.InVW c → ∃ y : Fin n, y.val = φ c ∧ y ∈ T ∧ y ∉ U)
    (h2 : ∀ c ∈ U, ¬ E.InVW c → ∀ c' ∈ U, ¬ E.InVW c' → φ c = φ c' → c = c')
    {q : Fin n} (hq : q ∈ T) (hqU : q ∉ U) (h3 : ∀ c ∈ U, ¬ E.InVW c → φ c ≠ q.val) : False := by
  have e := card_sdiff_eq hUk hTk hT hUT
  have hsub : insert q.val ((U.filter (fun x => ¬ E.InVW x)).image φ) ⊆ (T \ U).image (fun x => x.val) := by
    intro m hm
    rcases Finset.mem_insert.mp hm with hm | hm
    · rw [hm]
      exact Finset.mem_image.mpr ⟨q, Finset.mem_sdiff.mpr ⟨hq, hqU⟩, rfl⟩
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hm
      rw [Finset.mem_filter] at hc
      obtain ⟨y, hy, hyT, hyU⟩ := h1 c hc.1 hc.2
      exact Finset.mem_image.mpr ⟨y, Finset.mem_sdiff.mpr ⟨hyT, hyU⟩, hy⟩
  have hnot : q.val ∉ (U.filter (fun x => ¬ E.InVW x)).image φ := by
    intro hm
    obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp hm
    rw [Finset.mem_filter] at hc
    exact h3 c hc.1 hc.2 hce
  have hinj : Set.InjOn φ (U.filter (fun x => ¬ E.InVW x) : Finset (Fin n)) := by
    intro c hc c' hc' hcc
    rw [Finset.mem_coe, Finset.mem_filter] at hc hc'
    exact h2 c hc.1 hc.2 c' hc'.1 hc'.2 hcc
  have h4 := Finset.card_le_card hsub
  have h5 := Finset.card_image_le (s := T \ U) (f := fun x : Fin n => x.val)
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj] at h4
  omega

/-! ### Stuck vertices: Cases A and B of Lemma 4.5 -/

variable (E) in
/-- `U` is a vertex that meets `D`, and every element of `U ∩ D` is blocked for `U`. -/
structure Stuck (U : Finset (Fin n)) : Prop where
  ind : CycIndep U
  card : U.card = k
  meet : ∃ c ∈ U, ¬ E.InVW c
  block : ∀ c ∈ U, ¬ E.InVW c → ∃ Z, E.Col Z c ∧ ∀ x ∈ Z, x ∉ U

/-- Case A of Lemma 4.5: a stuck vertex `U` does not contain the colour `c₀ = q₀ - 1` of a special edge `{X₀, Y₀}` (with a run of length one
before `q₀`) if `X₀` misses `U`. For `q₀ ∈ V` this says that no element of `U` is blocked by a special vertex of type A. -/
theorem no_typeA {U : Finset (Fin n)} (hU : E.Stuck U) {X₀ Y₀ : Finset (Fin n)} {q₀ a₀ c₀ : Fin n} (hc₀ : c₀ ∈ U)
    (h₀ : E.Fl X₀ Y₀ q₀) (ha₀ : a₀.val + 2 = q₀.val) (haT₀ : E.InVW a₀) (hcq₀ : c₀.val + 1 = q₀.val) (hdis : ∀ x ∈ X₀, x ∉ U) :
    False := by
  have ht2 := E.t2
  have htn := E.tn
  -- `U` misses `V` on the first `t` positions, so no colour in `U` has type B
  obtain ⟨m, hmU, hmt⟩ := E.meets hU.ind hU.card
  have hmW : m ∈ E.W := (E.lt_T hmt).resolve_left fun h => hdis m ((h₀.agr m hmt).mpr h) hmU
  have kind : ∀ c ∈ U, ¬ E.InVW c →
      (∃ (X Y : Finset (Fin n)) (q a : Fin n), E.Fl X Y q ∧ a.val + 2 = q.val ∧ E.InVW a ∧ c.val + 1 = q.val ∧ q ∈ E.V ∧
        ∀ x ∈ X, x ∉ U) ∨
      (2 ≤ E.r ∧ 2 * E.r ≤ E.t ∧ ∃ (Y : Finset (Fin n)) (j : ℕ), j < E.r ∧ c.val = E.t + j ∧ ∀ x ∈ E.S Y j, x ∉ U) := by
    intro c hc hcD
    obtain ⟨Z, hZ, hZU⟩ := hU.block c hc hcD
    cases hZ with
    | A h ha haT hcq hq => exact Or.inl ⟨_, _, _, _, h, ha, haT, hcq, hq, hZU⟩
    | B h ha haT hcq hq => exact absurd hmU (hZU m ((Y_low h hmt).mpr hmW))
    | C h hq hr hj hcj => exact Or.inr ⟨hr, E.room ⟨_, _, _, h, hq⟩, _, _, hj, hcj, hZU⟩
  have hc₀D : ¬ E.InVW c₀ := flip_pred h₀ hcq₀
  obtain ⟨c₁, hc₁, hmax'⟩ := Finset.exists_max_image (U.filter (fun x => ¬ E.InVW x)) (fun x => x.val)
    ⟨c₀, Finset.mem_filter.mpr ⟨hc₀, hc₀D⟩⟩
  rw [Finset.mem_filter] at hc₁
  have hmax : ∀ c ∈ U, ¬ E.InVW c → c.val ≤ c₁.val := fun c hc hcD => hmax' c (Finset.mem_filter.mpr ⟨hc, hcD⟩)
  -- the largest colour in `U` has type A
  obtain ⟨X, Y, q, a, h, ha, haT, hcq, hq, hXU⟩ : ∃ (X Y : Finset (Fin n)) (q a : Fin n), E.Fl X Y q ∧ a.val + 2 = q.val ∧ E.InVW a ∧
      c₁.val + 1 = q.val ∧ q ∈ E.V ∧ ∀ x ∈ X, x ∉ U := by
    rcases kind c₁ hc₁.1 hc₁.2 with h | ⟨hr, _, Y, j, hj, hcj, _⟩
    · exact h
    · have h1 := typed_ge h₀ ha₀ haT₀ hcq₀ hr
      have h2 := hmax c₀ hc₀ hc₀D
      omega
  have hqt := flip_ge h
  -- the map `c ↦ c - 1` for type A and `t + j ↦ t - 2 - 2j` for chain colours, into `Y \ U`; it misses `q`
  refine count_contra (E := E) hU.card h.cardY (fun x hx => ((h.compl x).mp hx).1)
    (fun x hx hxT => (h.compl x).mpr ⟨hxT, fun h1 => hXU x h1 hx⟩)
    (fun c => if 2 ≤ E.r ∧ c.val < E.t + E.r then E.t - 2 - 2 * (c.val - E.t) else c.val - 1) ?_ ?_ (q := q)
    ((h.compl q).mpr ⟨h.mem, fun h1 => E.dis q hq (h.at_q.mp h1)⟩) (not_mem_succ hU.ind hcq hc₁.1) ?_
  · intro c hc hcD
    have hcc := hmax c hc hcD
    rcases kind c hc hcD with ⟨X', Y', q', a', h', ha', haT', hcq', hq', _⟩ | ⟨hr, hroom, Y', j, hj, hcj, hS⟩
    · have hnot : ¬ (2 ≤ E.r ∧ c.val < E.t + E.r) := by
        rintro ⟨hr, hlt⟩
        have := typed_ge h' ha' haT' hcq' hr
        omega
      have haW : a' ∈ E.W := (E.alt a' c q' (by omega) hcq' haT' hcD (Or.inl hq')).mp hq'
      refine ⟨a', ?_, (h.compl a').mpr ⟨Or.inr haW, fun h1 => E.dis a' ((h.before a' (by omega)).mp h1) haW⟩,
        fun h1 => not_mem_succ hU.ind (show a'.val + 1 = c.val by omega) h1 hc⟩
      rw [ite_eq_right hnot]
      omega
    · obtain ⟨y, hy⟩ : ∃ y : Fin n, y.val + 2 + 2 * j = E.t :=
        ⟨⟨E.t - 2 - 2 * j, by omega⟩, by show E.t - 2 - 2 * j + 2 + 2 * j = E.t; omega⟩
      have hyW : y ∈ E.W := (E.pW y (by omega)).mpr (by omega)
      refine ⟨y, ?_, (h.compl y).mpr ⟨Or.inr hyW, fun h1 => E.dis y ((h.before y (by omega)).mp h1) hyW⟩,
        hS y (mem_S.mpr (Or.inl ⟨by omega, hyW⟩))⟩
      rw [ite_eq_left ⟨hr, by omega⟩]
      omega
  · intro c hc hcD c' hc' hcD' he
    beta_reduce at he
    have hroom : ∀ c ∈ U, ¬ E.InVW c → 2 ≤ E.r → c.val < E.t + E.r → 2 * E.r ≤ E.t := fun c hc hcD hr hlt => by
      rcases kind c hc hcD with ⟨X', Y', q', a', h', ha', haT', hcq', _, _⟩ | ⟨_, h3, _⟩
      · have := typed_ge h' ha' haT' hcq' hr
        omega
      · exact h3
    have h1 := E.D_ge hcD
    have h1' := E.D_ge hcD'
    have h2 := hroom c hc hcD
    have h2' := hroom c' hc' hcD'
    apply Fin.ext
    split_ifs at he with h3 h4 h4
    · have := h2 h3.1 h3.2
      omega
    · omega
    · omega
    · omega
  · intro c hc hcD he
    have hcc := hmax c hc hcD
    split_ifs at he with h3
    · omega
    · omega

/-- Case B of Lemma 4.5, together with Case A: a stuck vertex contains no colour `c₀ = q₀ - 1` of a special edge with a run of length one
before `q₀`. -/
theorem no_typeB {U : Finset (Fin n)} (hU : E.Stuck U) {X₀ Y₀ : Finset (Fin n)} {q₀ a₀ c₀ : Fin n} (hc₀ : c₀ ∈ U)
    (h₀ : E.Fl X₀ Y₀ q₀) (ha₀ : a₀.val + 2 = q₀.val) (haT₀ : E.InVW a₀) (hcq₀ : c₀.val + 1 = q₀.val) : False := by
  have ht2 := E.t2
  have htn := E.tn
  have kind : ∀ c ∈ U, ¬ E.InVW c →
      (∃ (X Y : Finset (Fin n)) (q a : Fin n), E.Fl X Y q ∧ a.val + 2 = q.val ∧ E.InVW a ∧ c.val + 1 = q.val ∧ q ∈ E.W ∧
        ∀ x ∈ Y, x ∉ U) ∨
      (2 ≤ E.r ∧ 2 * E.r ≤ E.t ∧ ∃ (Y : Finset (Fin n)) (j : ℕ), j < E.r ∧ c.val = E.t + j ∧ ∀ x ∈ E.S Y j, x ∉ U) := by
    intro c hc hcD
    obtain ⟨Z, hZ, hZU⟩ := hU.block c hc hcD
    cases hZ with
    | A h ha haT hcq hq => exact (no_typeA hU hc h ha haT hcq hZU).elim
    | B h ha haT hcq hq => exact Or.inl ⟨_, _, _, _, h, ha, haT, hcq, hq, hZU⟩
    | C h hq hr hj hcj => exact Or.inr ⟨hr, E.room ⟨_, _, _, h, hq⟩, _, _, hj, hcj, hZU⟩
  have hc₀D : ¬ E.InVW c₀ := flip_pred h₀ hcq₀
  obtain ⟨c₁, hc₁, hmax'⟩ := Finset.exists_max_image (U.filter (fun x => ¬ E.InVW x)) (fun x => x.val)
    ⟨c₀, Finset.mem_filter.mpr ⟨hc₀, hc₀D⟩⟩
  rw [Finset.mem_filter] at hc₁
  have hmax : ∀ c ∈ U, ¬ E.InVW c → c.val ≤ c₁.val := fun c hc hcD => hmax' c (Finset.mem_filter.mpr ⟨hc, hcD⟩)
  obtain ⟨X, Y, q, a, h, ha, haT, hcq, hq, hYU⟩ : ∃ (X Y : Finset (Fin n)) (q a : Fin n), E.Fl X Y q ∧ a.val + 2 = q.val ∧ E.InVW a ∧
      c₁.val + 1 = q.val ∧ q ∈ E.W ∧ ∀ x ∈ Y, x ∉ U := by
    rcases kind c₁ hc₁.1 hc₁.2 with h | ⟨hr, _, Y, j, hj, hcj, _⟩
    · exact h
    · have h1 := typed_ge h₀ ha₀ haT₀ hcq₀ hr
      have h2 := hmax c₀ hc₀ hc₀D
      omega
  have hqt := flip_ge h
  -- the map `c ↦ c - 1` for type B, `t ↦ t - 1` and `t + j ↦ t + 1 - 2j` for chain colours, into `X \ U`; it misses `q`
  refine count_contra (E := E) hU.card h.cardX h.subX (fun x hx hxT => (flip_X_iff h x).mpr ⟨hxT, fun h1 => hYU x h1 hx⟩)
    (fun c => if 2 ≤ E.r ∧ c.val < E.t + E.r then (if c.val = E.t then E.t - 1 else E.t + 1 - 2 * (c.val - E.t)) else c.val - 1)
    ?_ ?_ (q := q) (h.at_q.mpr hq) (not_mem_succ hU.ind hcq hc₁.1) ?_
  · intro c hc hcD
    have hcc := hmax c hc hcD
    rcases kind c hc hcD with ⟨X', Y', q', a', h', ha', haT', hcq', hq', _⟩ | ⟨hr, hroom, Y', j, hj, hcj, hS⟩
    · have hnot : ¬ (2 ≤ E.r ∧ c.val < E.t + E.r) := by
        rintro ⟨hr, hlt⟩
        have := typed_ge h' ha' haT' hcq' hr
        omega
      have haV : a' ∈ E.V := haT'.resolve_right fun h1 =>
        E.dis q' ((E.alt a' c q' (by omega) hcq' haT' hcD (Or.inr hq')).mpr h1) hq'
      refine ⟨a', ?_, (h.before a' (by omega)).mpr haV, fun h1 => not_mem_succ hU.ind (show a'.val + 1 = c.val by omega) h1 hc⟩
      rw [ite_eq_right hnot]
      omega
    · rcases Nat.eq_zero_or_pos j with hj0 | hj0
      · obtain ⟨y, hy⟩ : ∃ y : Fin n, y.val + 1 = E.t := ⟨⟨E.t - 1, by omega⟩, by show E.t - 1 + 1 = E.t; omega⟩
        have hyV : y ∈ E.V := (E.pV y (by omega)).mpr (by omega)
        refine ⟨y, ?_, (h.agr y (by omega)).mpr hyV, fun h1 => not_mem_succ hU.ind (show y.val + 1 = c.val by omega) h1 hc⟩
        rw [ite_eq_left ⟨hr, by omega⟩, ite_eq_left (by omega)]
        omega
      · obtain ⟨y, hy⟩ : ∃ y : Fin n, y.val + 2 * j = E.t + 1 :=
          ⟨⟨E.t + 1 - 2 * j, by omega⟩, by show E.t + 1 - 2 * j + 2 * j = E.t + 1; omega⟩
        have hyV : y ∈ E.V := (E.pV y (by omega)).mpr (by omega)
        refine ⟨y, ?_, (h.agr y (by omega)).mpr hyV, hS y (mem_S.mpr (Or.inr (Or.inl ⟨by omega, by omega, hyV⟩)))⟩
        rw [ite_eq_left ⟨hr, by omega⟩, ite_eq_right (by omega)]
        omega
  · intro c hc hcD c' hc' hcD' he
    beta_reduce at he
    have hroom : ∀ c ∈ U, ¬ E.InVW c → 2 ≤ E.r → c.val < E.t + E.r → 2 * E.r ≤ E.t := fun c hc hcD hr hlt => by
      rcases kind c hc hcD with ⟨X', Y', q', a', h', ha', haT', hcq', _, _⟩ | ⟨_, h3, _⟩
      · have := typed_ge h' ha' haT' hcq' hr
        omega
      · exact h3
    have h1 := E.D_ge hcD
    have h1' := E.D_ge hcD'
    have h2 := hroom c hc hcD
    have h2' := hroom c' hc' hcD'
    have h5 : ¬ c.val + 1 = c'.val := fun h6 => not_mem_succ hU.ind h6 hc hc'
    have h5' : ¬ c'.val + 1 = c.val := fun h6 => not_mem_succ hU.ind h6 hc' hc
    apply Fin.ext
    by_cases h3 : 2 ≤ E.r ∧ c.val < E.t + E.r <;> by_cases h4 : 2 ≤ E.r ∧ c'.val < E.t + E.r
    · have h6 := h2 h3.1 h3.2
      rw [ite_eq_left h3, ite_eq_left h4] at he
      split_ifs at he <;> omega
    · have h6 := h2 h3.1 h3.2
      rw [ite_eq_left h3, ite_eq_right h4] at he
      split_ifs at he <;> omega
    · have h6 := h2' h4.1 h4.2
      rw [ite_eq_right h3, ite_eq_left h4] at he
      split_ifs at he <;> omega
    · rw [ite_eq_right h3, ite_eq_right h4] at he
      omega
  · intro c hc hcD he
    have hcc := hmax c hc hcD
    have h1 := E.D_ge hcD
    split_ifs at he <;> omega

/-- All colours in a stuck vertex are chain colours (Lemma 4.5, Cases A and B). -/
theorem all_chain {U : Finset (Fin n)} (hU : E.Stuck U) {c : Fin n} (hc : c ∈ U) (hcD : ¬ E.InVW c) :
    2 ≤ E.r ∧ 2 * E.r ≤ E.t ∧ ∃ (X Y : Finset (Fin n)) (q : Fin n) (j : ℕ), E.Fl X Y q ∧ q.val = E.t + E.r ∧ j < E.r ∧
      c.val = E.t + j ∧ ∀ x ∈ E.S Y j, x ∉ U := by
  obtain ⟨Z, hZ, hZU⟩ := hU.block c hc hcD
  cases hZ with
  | A h ha haT hcq hq => exact (no_typeA hU hc h ha haT hcq hZU).elim
  | B h ha haT hcq hq => exact (no_typeB hU hc h ha haT hcq).elim
  | C h hq hr hj hcj => exact ⟨hr, E.room ⟨_, _, _, h, hq⟩, _, _, _, _, h, hq, hj, hcj, hZU⟩

end CEdge

end SGCrit.Shape
