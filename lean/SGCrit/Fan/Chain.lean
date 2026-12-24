import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic

/-!
# A parity lemma for chains of sign vectors

A sign vector of length `n` is given by the disjoint sets `P`, `N` of its positive and negative coordinates. A maximal
chain of nonzero sign vectors `A_0 < A_1 < ⋯ < A_{n-1}` adds one coordinate at a time; it is encoded by a permutation
(coordinate `x` is added at step `c.1 x`) and by the signs `c.2` of the coordinates (`Ch n`).

Let `σ` give a sign to every nonzero sign vector, with `σ(-A) = -σ(A)`. Then the number of maximal chains with
`σ(A_j) = (-1)^j` for all `j` is odd; in particular such a chain exists (`exists_alt_chain`). This is a case of the
combinatorial lemma of Ky Fan (*A generalization of Tucker's combinatorial lemma with topological applications*, Ann. of
Math. 56 (1952)) for the first barycentric subdivision of the boundary of the cross-polytope, with the labels
`σ(A) · |A|`. The proof is the usual parity count, by induction on the number of coordinates in use:

* `Low m c`: the coordinates `m, …, n - 1` are added last, in their order and with sign `+`. These chains are the maximal
  chains on the first `m` coordinates; `cnt σ m` counts, modulo 2, those with `σ(A_j) = (-1)^j` for all `j < m`.
* `word_parity`: deleting one place of a word of `m + 1` signs gives the alternating word of length `m` that starts with
  `+` for an odd number of places if and only if the word itself alternates.
* Deleting a place `i < m` of a chain on `m + 1` coordinates leaves a chain that two chains share, `c` and the chain with the
  steps `i` and `i + 1` exchanged; deleting the last place leaves a chain shared by `c` and the chain with the sign of the
  last coordinate changed. In the half where the coordinate `m` has sign `+` the second chain is missing exactly when `m` is
  added last, that is, for the chains on the first `m` coordinates (`cnt_succ`).

`exists_level`: if moreover a level `g` never decreases along the order and determines the sign on comparable vectors of the
same level, some sign vector has level at least `n` (when all levels are at least `1`).
-/

namespace SGCrit.Fan

/-! ### Indicators modulo 2 and words of signs -/

theorem z2_self (a : ZMod 2) : a + a = 0 := by
  revert a
  decide

theorem z2_aba (a b : ZMod 2) : a + b + a = b := by
  revert a b
  decide

open Classical in
/-- The indicator of a proposition, in `ZMod 2`. -/
noncomputable def ind2 (p : Prop) : ZMod 2 := if p then 1 else 0

theorem ind2_pos {p : Prop} (h : p) : ind2 p = 1 := by simp [ind2, h]

theorem ind2_neg {p : Prop} (h : ¬ p) : ind2 p = 0 := by simp [ind2, h]

theorem ind2_congr {p q : Prop} (h : p ↔ q) : ind2 p = ind2 q := congrArg ind2 (propext h)

theorem ind2_split (p q : Prop) : ind2 p = ind2 (p ∧ q) + ind2 (p ∧ ¬ q) := by
  by_cases hp : p
  · by_cases hq : q
    · rw [ind2_pos hp, ind2_pos (p := p ∧ q) ⟨hp, hq⟩, ind2_neg (p := p ∧ ¬ q) (fun h => h.2 hq), add_zero]
    · rw [ind2_pos hp, ind2_neg (p := p ∧ q) (fun h => hq h.2), ind2_pos (p := p ∧ ¬ q) ⟨hp, hq⟩, zero_add]
  · rw [ind2_neg hp, ind2_neg (p := p ∧ q) (fun h => hp h.1), ind2_neg (p := p ∧ ¬ q) (fun h => hp h.1), add_zero]

/-- All places before `i` are marked and all places after `i`, up to `m`, are not: deleting the place `i` leaves a word in
which the sign at every place is the alternating one. -/
def Good (v : ℕ → Prop) (i m : ℕ) : Prop := (∀ j, j < i → v j) ∧ ∀ j, i < j → j ≤ m → ¬ v j

theorem word_parity (v : ℕ → Prop) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), ind2 (Good v i m) =
      ind2 (∀ j, j ≤ m → v j) + ind2 (∀ j, j ≤ m → ¬ v j) := by
  induction m with
  | zero =>
    have h0 : Good v 0 0 :=
      ⟨fun j hj => absurd hj (Nat.not_lt_zero j), fun j h1 h2 => absurd h1 (by omega)⟩
    rw [Finset.sum_range_one, ind2_pos h0]
    by_cases hv : v 0
    · rw [ind2_pos (p := ∀ j, j ≤ 0 → v j) (fun j hj => by rwa [Nat.le_zero.mp hj]),
        ind2_neg (p := ∀ j, j ≤ 0 → ¬ v j) (fun h => h 0 le_rfl hv), add_zero]
    · rw [ind2_neg (p := ∀ j, j ≤ 0 → v j) (fun h => hv (h 0 le_rfl)),
        ind2_pos (p := ∀ j, j ≤ 0 → ¬ v j) (fun j hj => by rwa [Nat.le_zero.mp hj]), zero_add]
  | succ m ih =>
    have hlast : Good v (m + 1) (m + 1) ↔ ∀ j, j ≤ m → v j :=
      ⟨fun h j hj => h.1 j (by omega),
        fun h => ⟨fun j hj => h j (by omega), fun j h1 h2 => absurd h1 (by omega)⟩⟩
    have hstep : ∀ i ∈ Finset.range (m + 1), (Good v i (m + 1) ↔ Good v i m ∧ ¬ v (m + 1)) := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, fun j h3 h4 => h2 j h3 (by omega)⟩, h2 (m + 1) (by omega) le_rfl⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, fun j h4 h5 => ?_⟩
        rcases Nat.lt_or_ge m j with h6 | h6
        · obtain rfl : j = m + 1 := by omega
          exact h3
        · exact h2 j h4 h6
    have hall : ∀ q : ℕ → Prop, q (m + 1) → ((∀ j, j ≤ m → q j) ↔ ∀ j, j ≤ m + 1 → q j) := by
      intro q hq
      constructor
      · intro h j hj
        rcases Nat.lt_or_ge m j with h6 | h6
        · obtain rfl : j = m + 1 := by omega
          exact hq
        · exact h j h6
      · exact fun h j hj => h j (by omega)
    rw [Finset.sum_range_succ, ind2_congr hlast]
    by_cases hv : v (m + 1)
    · rw [Finset.sum_eq_zero (fun i hi => ind2_neg (fun h => ((hstep i hi).mp h).2 hv)),
        ind2_neg (p := ∀ j, j ≤ m + 1 → ¬ v j) (fun h => h (m + 1) le_rfl hv), zero_add, add_zero]
      exact ind2_congr (hall v hv)
    · rw [Finset.sum_congr rfl (fun i hi => ind2_congr ((hstep i hi).trans (and_iff_left hv))), ih,
        ind2_neg (p := ∀ j, j ≤ m + 1 → v j) (fun h => hv (h (m + 1) le_rfl)), zero_add, z2_aba]
      exact ind2_congr (hall (fun j => ¬ v j) hv)

/-- A fixed-point free involution that preserves `p` shows that the number of `c` with `p c` is even. -/
theorem sum_invol {α : Type*} [Fintype α] (p : α → Prop) (g : α → α) (hg : ∀ c, g (g c) = c)
    (hne : ∀ c, g c ≠ c) (hp : ∀ c, p c → p (g c)) : ∑ c : α, ind2 (p c) = 0 := by
  refine Finset.sum_involution (fun c _ => g c) (fun c _ => ?_) (fun c _ _ => hne c)
    (fun c _ => Finset.mem_univ _) (fun c _ => hg c)
  have h : p (g c) ↔ p c := ⟨fun h => by have h1 := hp _ h; rwa [hg] at h1, hp c⟩
  rw [ind2_congr h, z2_self]

/-! ### Chains -/

variable {n : ℕ}

/-- A maximal chain of nonzero sign vectors of length `n`: coordinate `x` is added at step `c.1 x`, with sign `c.2 x`
(`true` for `+`). -/
abbrev Ch (n : ℕ) : Type := Equiv.Perm (Fin n) × (Fin n → Bool)

/-- The positive coordinates of the member `A_j` of the chain `c`. -/
def pos (c : Ch n) (j : ℕ) : Finset (Fin n) := Finset.univ.filter (fun x => (c.1 x).val ≤ j ∧ c.2 x = true)

/-- The negative coordinates of the member `A_j` of the chain `c`. -/
def neg (c : Ch n) (j : ℕ) : Finset (Fin n) := Finset.univ.filter (fun x => (c.1 x).val ≤ j ∧ c.2 x = false)

theorem mem_pos {c : Ch n} {j : ℕ} {x : Fin n} : x ∈ pos c j ↔ (c.1 x).val ≤ j ∧ c.2 x = true := by
  unfold pos
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ x)

theorem mem_neg {c : Ch n} {j : ℕ} {x : Fin n} : x ∈ neg c j ↔ (c.1 x).val ≤ j ∧ c.2 x = false := by
  unfold neg
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ x)

theorem disj_pos_neg (c : Ch n) (j : ℕ) : Disjoint (pos c j) (neg c j) := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  have e1 := (mem_pos.mp h1).2
  rw [(mem_neg.mp h2).2] at e1
  exact Bool.noConfusion e1

theorem nonempty_pos_neg (c : Ch n) {j : ℕ} (hj : j < n) : (pos c j ∪ neg c j).Nonempty := by
  have h : (c.1 (c.1.symm ⟨j, hj⟩)).val ≤ j := le_of_eq (congrArg Fin.val (Equiv.apply_symm_apply c.1 ⟨j, hj⟩))
  refine ⟨c.1.symm ⟨j, hj⟩, Finset.mem_union.mpr ?_⟩
  cases hb : c.2 (c.1.symm ⟨j, hj⟩) with
  | true => exact Or.inl (mem_pos.mpr ⟨h, hb⟩)
  | false => exact Or.inr (mem_neg.mpr ⟨h, hb⟩)

theorem pos_mono (c : Ch n) {i j : ℕ} (h : i ≤ j) : pos c i ⊆ pos c j := fun _ hx =>
  mem_pos.mpr ⟨(mem_pos.mp hx).1.trans h, (mem_pos.mp hx).2⟩

theorem neg_mono (c : Ch n) {i j : ℕ} (h : i ≤ j) : neg c i ⊆ neg c j := fun _ hx =>
  mem_neg.mpr ⟨(mem_neg.mp hx).1.trans h, (mem_neg.mp hx).2⟩

theorem pos_congr {c c' : Ch n} {j : ℕ} (h : ∀ x, (c.1 x).val ≤ j ↔ (c'.1 x).val ≤ j)
    (h' : ∀ x, (c.1 x).val ≤ j → c.2 x = c'.2 x) : pos c j = pos c' j := by
  ext x
  rw [mem_pos, mem_pos]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(h x).mp h1, (h' x h1).symm.trans h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(h x).mpr h1, (h' x ((h x).mpr h1)).trans h2⟩

theorem neg_congr {c c' : Ch n} {j : ℕ} (h : ∀ x, (c.1 x).val ≤ j ↔ (c'.1 x).val ≤ j)
    (h' : ∀ x, (c.1 x).val ≤ j → c.2 x = c'.2 x) : neg c j = neg c' j := by
  ext x
  rw [mem_neg, mem_neg]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(h x).mp h1, (h' x h1).symm.trans h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(h x).mpr h1, (h' x ((h x).mpr h1)).trans h2⟩

/-- The member `A_j` of the chain `c` has the sign `(-1)^j`. -/
def Mk (σ : Finset (Fin n) → Finset (Fin n) → Bool) (c : Ch n) (j : ℕ) : Prop :=
  σ (pos c j) (neg c j) = decide (j % 2 = 0)

theorem Mk_congr {σ : Finset (Fin n) → Finset (Fin n) → Bool} {c c' : Ch n} {j : ℕ}
    (h : ∀ x, (c.1 x).val ≤ j ↔ (c'.1 x).val ≤ j) (h' : ∀ x, (c.1 x).val ≤ j → c.2 x = c'.2 x) :
    Mk σ c j ↔ Mk σ c' j := by
  unfold Mk
  rw [pos_congr h h', neg_congr h h']

/-- The coordinates from `m` on are added last, in their order and with sign `+`. -/
def Low (m : ℕ) (c : Ch n) : Prop := ∀ i : Fin n, m ≤ i.val → c.1 i = i ∧ c.2 i = true

theorem Low.le {m : ℕ} {c : Ch n} (h : Low (m + 1) c) {x : Fin n} (hx : (c.1 x).val ≤ m) : x.val ≤ m := by
  by_contra hc
  rw [(h x (by omega)).1] at hx
  exact hc hx

theorem low_iff {m : ℕ} (hm : m < n) (c : Ch n) :
    Low m c ↔ (Low (m + 1) c ∧ c.2 ⟨m, hm⟩ = true) ∧ c.1 ⟨m, hm⟩ = ⟨m, hm⟩ := by
  constructor
  · intro h
    exact ⟨⟨fun i hi => h i (by omega), (h ⟨m, hm⟩ le_rfl).2⟩, (h ⟨m, hm⟩ le_rfl).1⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩ i hi
    rcases Nat.lt_or_ge m i.val with h4 | h4
    · exact h1 i h4
    · obtain rfl : i = ⟨m, hm⟩ := Fin.ext (le_antisymm h4 hi)
      exact ⟨h3, h2⟩

/-- The number of chains on the first `m` coordinates with the signs `(-1)^j`, modulo 2. -/
noncomputable def cnt (σ : Finset (Fin n) → Finset (Fin n) → Bool) (m : ℕ) : ZMod 2 :=
  ∑ c : Ch n, ind2 (Low m c ∧ ∀ j, j < m → Mk σ c j)

theorem cnt_zero (σ : Finset (Fin n) → Finset (Fin n) → Bool) : cnt σ 0 = 1 := by
  unfold cnt
  rw [Finset.sum_eq_single ((Equiv.refl (Fin n), fun _ => true) : Ch n)]
  · exact ind2_pos ⟨fun i _ => ⟨rfl, rfl⟩, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  · intro c _ hc
    apply ind2_neg
    rintro ⟨h, -⟩
    exact hc (Prod.ext (Equiv.ext (fun i => (h i (Nat.zero_le _)).1)) (funext (fun i => (h i (Nat.zero_le _)).2)))
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ### The antipode on the first `m + 1` coordinates -/

/-- Change the signs of the coordinates `0, …, m`. -/
def anti (m : ℕ) (c : Ch n) : Ch n := (c.1, fun x => if x.val ≤ m then !c.2 x else c.2 x)

theorem anti_anti (m : ℕ) (c : Ch n) : anti m (anti m c) = c := by
  refine Prod.ext rfl (funext (fun x => ?_))
  show (if x.val ≤ m then !(if x.val ≤ m then !c.2 x else c.2 x) else (if x.val ≤ m then !c.2 x else c.2 x)) = c.2 x
  by_cases hx : x.val ≤ m
  · simp [hx]
  · simp [hx]

theorem anti_snd_of_le {m : ℕ} (c : Ch n) {x : Fin n} (hx : x.val ≤ m) : (anti m c).2 x = !c.2 x := by
  show (if x.val ≤ m then !c.2 x else c.2 x) = !c.2 x
  simp [hx]

theorem anti_snd_of_gt {m : ℕ} (c : Ch n) {x : Fin n} (hx : m + 1 ≤ x.val) : (anti m c).2 x = c.2 x := by
  show (if x.val ≤ m then !c.2 x else c.2 x) = c.2 x
  have h : ¬ x.val ≤ m := by omega
  simp [h]

theorem low_anti {m : ℕ} (c : Ch n) : Low (m + 1) (anti m c) ↔ Low (m + 1) c := by
  constructor
  · intro h i hi
    have h1 := h i hi
    rw [anti_snd_of_gt c hi] at h1
    exact h1
  · intro h i hi
    rw [anti_snd_of_gt c hi]
    exact h i hi

theorem Mk_anti {σ : Finset (Fin n) → Finset (Fin n) → Bool}
    (hσ : ∀ P N : Finset (Fin n), Disjoint P N → (P ∪ N).Nonempty → σ N P = !σ P N) {m : ℕ} (hm : m < n) {c : Ch n}
    (hc : Low (m + 1) c) {j : ℕ} (hj : j ≤ m) : Mk σ (anti m c) j ↔ ¬ Mk σ c j := by
  have e1 : pos (anti m c) j = neg c j := by
    ext x
    rw [mem_pos, mem_neg]
    refine and_congr_right (fun h => ?_)
    rw [anti_snd_of_le c (hc.le (le_trans h hj))]
    cases c.2 x <;> simp
  have e2 : neg (anti m c) j = pos c j := by
    ext x
    rw [mem_pos, mem_neg]
    refine and_congr_right (fun h => ?_)
    rw [anti_snd_of_le c (hc.le (le_trans h hj))]
    cases c.2 x <;> simp
  unfold Mk
  rw [e1, e2, hσ _ _ (disj_pos_neg c j) (nonempty_pos_neg c (by omega))]
  cases σ (pos c j) (neg c j) <;> cases decide (j % 2 = 0) <;> simp

theorem sum_anti {σ : Finset (Fin n) → Finset (Fin n) → Bool}
    (hσ : ∀ P N : Finset (Fin n), Disjoint P N → (P ∪ N).Nonempty → σ N P = !σ P N) {m : ℕ} (hm : m < n) :
    ∑ c : Ch n, ind2 ((Low (m + 1) c ∧ c.2 ⟨m, hm⟩ = true) ∧ ∀ j, j ≤ m → ¬ Mk σ c j) =
      ∑ c : Ch n, ind2 ((Low (m + 1) c ∧ ¬ c.2 ⟨m, hm⟩ = true) ∧ ∀ j, j ≤ m → Mk σ c j) := by
  rw [← Equiv.sum_comp (Function.Involutive.toPerm (anti m) (anti_anti (n := n) m))
    (fun c : Ch n => ind2 ((Low (m + 1) c ∧ ¬ c.2 ⟨m, hm⟩ = true) ∧ ∀ j, j ≤ m → Mk σ c j))]
  refine Finset.sum_congr rfl (fun c _ => ind2_congr ?_)
  show _ ↔ (Low (m + 1) (anti m c) ∧ ¬ (anti m c).2 ⟨m, hm⟩ = true) ∧ ∀ j, j ≤ m → Mk σ (anti m c) j
  rw [low_anti, anti_snd_of_le c (le_refl m)]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, by rw [h2]; simp⟩, fun j hj => (Mk_anti hσ hm h1 hj).mpr (h3 j hj)⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, ?_⟩, fun j hj => (Mk_anti hσ hm h1 hj).mp (h3 j hj)⟩
    cases hb : c.2 ⟨m, hm⟩ with
    | true => rfl
    | false => exact absurd (by rw [hb]; rfl) h2

/-! ### Exchanging two consecutive steps -/

theorem swap_val_le {i j : ℕ} (h : i + 1 < n) (hij : j ≠ i) (y : Fin n) :
    (Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, h⟩ y).val ≤ j ↔ y.val ≤ j := by
  by_cases h1 : y = ⟨i, by omega⟩
  · rw [h1, Equiv.swap_apply_left]
    show i + 1 ≤ j ↔ i ≤ j
    omega
  · by_cases h2 : y = ⟨i + 1, h⟩
    · rw [h2, Equiv.swap_apply_right]
      show i ≤ j ↔ i + 1 ≤ j
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Exchange the steps `i` and `i + 1` of a chain. -/
def exch (i : ℕ) (h : i + 1 < n) (c : Ch n) : Ch n :=
  (c.1.trans (Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, h⟩), c.2)

theorem sum_exch (σ : Finset (Fin n) → Finset (Fin n) → Bool) {m : ℕ} (hm : m < n) {i : ℕ} (hi : i < m) :
    ∑ c : Ch n, ind2 ((Low (m + 1) c ∧ c.2 ⟨m, hm⟩ = true) ∧ Good (Mk σ c) i m) = 0 := by
  have h : i + 1 < n := by omega
  have hMk : ∀ (c : Ch n) (j : ℕ), j ≠ i → (Mk σ c j ↔ Mk σ (exch i h c) j) := fun c j hj =>
    Mk_congr (fun x => (swap_val_le h hj (c.1 x)).symm) (fun x _ => rfl)
  apply sum_invol _ (exch i h)
  · intro c
    refine Prod.ext (Equiv.ext (fun x => ?_)) rfl
    exact Equiv.swap_apply_self _ _ _
  · intro c hc
    have h1 := congrArg (fun d : Ch n => d.1 (c.1.symm ⟨i, by omega⟩)) hc
    have h2 : Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, h⟩ (c.1 (c.1.symm ⟨i, by omega⟩)) =
        c.1 (c.1.symm ⟨i, by omega⟩) := h1
    rw [Equiv.apply_symm_apply, Equiv.swap_apply_left] at h2
    have h3 := congrArg Fin.val h2
    simp only at h3
    omega
  · rintro c ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨fun x hx => ⟨?_, (h1 x hx).2⟩, h2⟩, fun j hj => (hMk c j (by omega)).mp (h3 j hj),
      fun j hj1 hj2 h5 => h4 j hj1 hj2 ((hMk c j (by omega)).mpr h5)⟩
    show Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, h⟩ (c.1 x) = x
    rw [(h1 x hx).1]
    apply Equiv.swap_apply_of_ne_of_ne
    · intro e
      have := congrArg Fin.val e
      simp only at this
      omega
    · intro e
      have := congrArg Fin.val e
      simp only at this
      omega

/-! ### Changing the sign of the last coordinate -/

/-- Change the sign of the coordinate added at step `M`. -/
def flip (M : Fin n) (c : Ch n) : Ch n := (c.1, Function.update c.2 (c.1.symm M) (!c.2 (c.1.symm M)))

theorem sum_flip (σ : Finset (Fin n) → Finset (Fin n) → Bool) {m : ℕ} (hm : m < n) :
    ∑ c : Ch n, ind2 (((Low (m + 1) c ∧ c.2 ⟨m, hm⟩ = true) ∧ ∀ j, j < m → Mk σ c j) ∧
      ¬ c.1 ⟨m, hm⟩ = ⟨m, hm⟩) = 0 := by
  apply sum_invol _ (flip ⟨m, hm⟩)
  · intro c
    refine Prod.ext rfl ?_
    show Function.update (Function.update c.2 (c.1.symm ⟨m, hm⟩) (!c.2 (c.1.symm ⟨m, hm⟩))) (c.1.symm ⟨m, hm⟩)
      (!(Function.update c.2 (c.1.symm ⟨m, hm⟩) (!c.2 (c.1.symm ⟨m, hm⟩)) (c.1.symm ⟨m, hm⟩))) = c.2
    rw [Function.update_self, Function.update_idem, Bool.not_not, Function.update_eq_self]
  · intro c hc
    have h1 : Function.update c.2 (c.1.symm ⟨m, hm⟩) (!c.2 (c.1.symm ⟨m, hm⟩)) (c.1.symm ⟨m, hm⟩) =
        c.2 (c.1.symm ⟨m, hm⟩) := congrFun (congrArg Prod.snd hc) _
    rw [Function.update_self] at h1
    cases hb : c.2 (c.1.symm ⟨m, hm⟩) with
    | true => rw [hb] at h1; exact Bool.noConfusion h1
    | false => rw [hb] at h1; exact Bool.noConfusion h1
  · rintro c ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    have hp : ∀ x : Fin n, c.1 x ≠ ⟨m, hm⟩ → (flip ⟨m, hm⟩ c).2 x = c.2 x := by
      intro x hx
      show Function.update c.2 (c.1.symm ⟨m, hm⟩) (!c.2 (c.1.symm ⟨m, hm⟩)) x = c.2 x
      apply Function.update_of_ne
      intro e
      apply hx
      rw [e, Equiv.apply_symm_apply]
    refine ⟨⟨⟨fun x hx => ⟨(h1 x hx).1, ?_⟩, ?_⟩, fun j hj => ?_⟩, h4⟩
    · rw [hp x (fun e => ?_)]
      · exact (h1 x hx).2
      · rw [(h1 x hx).1] at e
        have := congrArg Fin.val e
        simp only at this
        omega
    · rw [hp _ h4]
      exact h2
    · refine (Mk_congr (c := c) (c' := flip ⟨m, hm⟩ c) (fun x => Iff.rfl)
        (fun x hx => (hp x (fun e => ?_)).symm)).mp (h3 j hj)
      rw [e] at hx
      simp only at hx
      omega

/-! ### The induction -/

theorem cnt_succ {σ : Finset (Fin n) → Finset (Fin n) → Bool}
    (hσ : ∀ P N : Finset (Fin n), Disjoint P N → (P ∪ N).Nonempty → σ N P = !σ P N) {m : ℕ} (hm : m < n) :
    cnt σ (m + 1) = cnt σ m := by
  -- count the pairs (chain in the half where the coordinate `m` has sign `+`, deleted place) in two ways
  have e1 : ∑ c : Ch n, ∑ i ∈ Finset.range (m + 1),
      ind2 ((Low (m + 1) c ∧ c.2 ⟨m, hm⟩ = true) ∧ Good (Mk σ c) i m) = cnt σ (m + 1) := by
    have h1 : ∀ c : Ch n, ∑ i ∈ Finset.range (m + 1),
        ind2 ((Low (m + 1) c ∧ c.2 ⟨m, hm⟩ = true) ∧ Good (Mk σ c) i m) =
        ind2 ((Low (m + 1) c ∧ c.2 ⟨m, hm⟩ = true) ∧ ∀ j, j ≤ m → Mk σ c j) +
          ind2 ((Low (m + 1) c ∧ c.2 ⟨m, hm⟩ = true) ∧ ∀ j, j ≤ m → ¬ Mk σ c j) := by
      intro c
      by_cases hA : Low (m + 1) c ∧ c.2 ⟨m, hm⟩ = true
      · have e : ∀ q : Prop, ind2 ((Low (m + 1) c ∧ c.2 ⟨m, hm⟩ = true) ∧ q) = ind2 q := fun q =>
          ind2_congr (and_iff_right hA)
        rw [e, e, ← word_parity]
        exact Finset.sum_congr rfl (fun i _ => e _)
      · have e : ∀ q : Prop, ind2 ((Low (m + 1) c ∧ c.2 ⟨m, hm⟩ = true) ∧ q) = 0 := fun q =>
          ind2_neg (fun h => hA h.1)
        rw [e, e, add_zero]
        exact Finset.sum_eq_zero (fun i _ => e _)
    rw [Finset.sum_congr rfl (fun c _ => h1 c), Finset.sum_add_distrib, sum_anti hσ hm, ← Finset.sum_add_distrib]
    unfold cnt
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [ind2_split (Low (m + 1) c ∧ ∀ j, j < m + 1 → Mk σ c j) (c.2 ⟨m, hm⟩ = true)]
    refine congrArg₂ (· + ·) (ind2_congr ?_) (ind2_congr ?_)
    · exact ⟨fun h => ⟨⟨h.1.1, fun j hj => h.2 j (by omega)⟩, h.1.2⟩,
        fun h => ⟨⟨h.1.1, h.2⟩, fun j hj => h.1.2 j (by omega)⟩⟩
    · exact ⟨fun h => ⟨⟨h.1.1, fun j hj => h.2 j (by omega)⟩, h.1.2⟩,
        fun h => ⟨⟨h.1.1, h.2⟩, fun j hj => h.1.2 j (by omega)⟩⟩
  rw [← e1, Finset.sum_comm, Finset.sum_range_succ,
    Finset.sum_eq_zero (fun i hi => sum_exch σ hm (Finset.mem_range.mp hi)), zero_add]
  have e2 : ∀ c : Ch n, ind2 ((Low (m + 1) c ∧ c.2 ⟨m, hm⟩ = true) ∧ Good (Mk σ c) m m) =
      ind2 (Low m c ∧ ∀ j, j < m → Mk σ c j) +
        ind2 (((Low (m + 1) c ∧ c.2 ⟨m, hm⟩ = true) ∧ ∀ j, j < m → Mk σ c j) ∧ ¬ c.1 ⟨m, hm⟩ = ⟨m, hm⟩) := by
    intro c
    have h1 : ((Low (m + 1) c ∧ c.2 ⟨m, hm⟩ = true) ∧ Good (Mk σ c) m m) ↔
        ((Low (m + 1) c ∧ c.2 ⟨m, hm⟩ = true) ∧ ∀ j, j < m → Mk σ c j) :=
      and_congr_right (fun _ => ⟨fun h => h.1, fun h => ⟨h, fun j h2 h3 => absurd h2 (by omega)⟩⟩)
    rw [ind2_congr h1, ind2_split _ (c.1 ⟨m, hm⟩ = ⟨m, hm⟩)]
    refine congrArg₂ (· + ·) (ind2_congr ?_) rfl
    rw [low_iff hm c]
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  rw [Finset.sum_congr rfl (fun c _ => e2 c), Finset.sum_add_distrib, sum_flip σ hm, add_zero]
  rfl

/-- The number of chains on the first `m` coordinates with the signs `+, -, +, …` is odd; for `m = n` these are the maximal
chains with these signs. -/
theorem cnt_eq_one {σ : Finset (Fin n) → Finset (Fin n) → Bool}
    (hσ : ∀ P N : Finset (Fin n), Disjoint P N → (P ∪ N).Nonempty → σ N P = !σ P N) (m : ℕ) (hm : m ≤ n) :
    cnt σ m = 1 := by
  induction m with
  | zero => exact cnt_zero σ
  | succ m ih => rw [cnt_succ hσ (by omega), ih (by omega)]

/-- For an antisymmetric sign function on the nonzero sign vectors there is a maximal chain whose members have the signs
`+, -, +, …`. -/
theorem exists_alt_chain {σ : Finset (Fin n) → Finset (Fin n) → Bool}
    (hσ : ∀ P N : Finset (Fin n), Disjoint P N → (P ∪ N).Nonempty → σ N P = !σ P N) :
    ∃ c : Ch n, ∀ j, j < n → Mk σ c j := by
  by_contra hno
  have h1 := cnt_eq_one hσ n le_rfl
  have h0 : cnt σ n = 0 := Finset.sum_eq_zero (fun c _ => ind2_neg (fun h => hno ⟨c, h.2⟩))
  rw [h0] at h1
  exact absurd h1 (by decide)

/-- A level that never decreases along the order, is at least `1`, and determines the sign on comparable sign vectors of
the same level takes a value at least `n`. -/
theorem exists_level {σ : Finset (Fin n) → Finset (Fin n) → Bool}
    (hσ : ∀ P N : Finset (Fin n), Disjoint P N → (P ∪ N).Nonempty → σ N P = !σ P N)
    (g : Finset (Fin n) → Finset (Fin n) → ℕ)
    (hg : ∀ P N P' N' : Finset (Fin n), P ⊆ P' → N ⊆ N' → Disjoint P' N' → (P ∪ N).Nonempty →
      g P N < g P' N' ∨ (g P N = g P' N' ∧ σ P N = σ P' N'))
    (h1 : ∀ P N : Finset (Fin n), Disjoint P N → (P ∪ N).Nonempty → 1 ≤ g P N) (hn : 1 ≤ n) :
    ∃ P N : Finset (Fin n), Disjoint P N ∧ n ≤ g P N := by
  obtain ⟨c, hc⟩ := exists_alt_chain hσ
  have key : ∀ j, j < n → j + 1 ≤ g (pos c j) (neg c j) := by
    intro j
    induction j with
    | zero => exact fun hj => h1 _ _ (disj_pos_neg c 0) (nonempty_pos_neg c hj)
    | succ j ih =>
      intro hj
      have h2 := ih (by omega)
      rcases hg _ _ _ _ (pos_mono c (Nat.le_succ j)) (neg_mono c (Nat.le_succ j)) (disj_pos_neg c (j + 1))
        (nonempty_pos_neg c (by omega)) with h3 | ⟨-, h3⟩
      · have h4 : g (pos c j) (neg c j) < g (pos c (j + 1)) (neg c (j + 1)) := h3
        omega
      · exfalso
        have h4 : σ (pos c j) (neg c j) = decide (j % 2 = 0) := hc j (by omega)
        have h5 : σ (pos c (j + 1)) (neg c (j + 1)) = decide ((j + 1) % 2 = 0) := hc (j + 1) hj
        have h6 : decide (j % 2 = 0) = decide ((j + 1) % 2 = 0) := h4.symm.trans (h3.trans h5)
        rw [decide_eq_decide] at h6
        omega
  exact ⟨pos c (n - 1), neg c (n - 1), disj_pos_neg c _, by have := key (n - 1) (by omega); omega⟩

end SGCrit.Fan
