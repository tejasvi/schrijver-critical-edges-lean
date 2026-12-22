import SGCrit.Count

/-!
# Lemma 3.1 (Section 4 of the note)

`Blocks Z U c` collects the properties of a recoloured vertex `Z_e` with `c_e = c` and `Z_e ∩ U = ∅` that the
proof of Lemma 3.1 uses:
* `Z ⊆ V ∪ W` and `|Z| = k`;
* `Z ∩ U = ∅`;
* `c + 1 ∉ Z`, with `c + 1 < n`;
* `Z` agrees before `c` with `V` if `c` has type A, and with `W` if `c` has type B (part of property (P1)).

`key`: if `U ∩ D` is nonempty, then some element of `U ∩ D` is not blocked in this sense. The proof follows
Section 4: Claim 1 (`claim1_left` with `right_count`), Claim 2 (`right_count`), Claim 3 (`claim3`), and
Claim 4 (`claim4`).
-/

namespace SGCrit

namespace Edge

variable {n k : ℕ} (E : Edge n k)

/-- The base of `c ∈ D`: `V` if `c` has type A (`c + 1 ∈ V`), and `W` if `c` has type B. -/
def base (c : Fin n) : Finset (Fin n) := if cycSucc c ∈ E.V then E.V else E.W

theorem base_of_A {c : Fin n} (h : cycSucc c ∈ E.V) : E.base c = E.V := ite_eq_left h

theorem base_of_B {c : Fin n} (h : cycSucc c ∉ E.V) : E.base c = E.W := ite_eq_right h

/-- The properties of `Z_e` (with `c_e = c` and `Z_e ∩ U = ∅`) used in the proof of Lemma 3.1. -/
def Blocks (Z U : Finset (Fin n)) (c : Fin n) : Prop :=
  Z ⊆ E.V ∪ E.W ∧ Z.card = k ∧ Disjoint Z U ∧ cycSucc c ∉ Z ∧ c.val + 1 < n ∧
    ∀ x : Fin n, x.val < c.val → (x ∈ Z ↔ x ∈ E.base c)

theorem blocks_not_mem {Z U : Finset (Fin n)} {c : Fin n} (hZ : E.Blocks Z U c) {x : Fin n}
    (hxU : x ∈ U) (hx : x.val < c.val) : x ∉ E.base c := fun hxB =>
  Finset.disjoint_left.mp hZ.2.2.1 ((hZ.2.2.2.2.2 x hx).mpr hxB) hxU

/-! ### Splitting counts at a position -/

theorem cnt_split_lt {S : Finset (Fin n)} {c : Fin n} (hc : c ∉ S) :
    cnt (· ∈ S) = cnt (fun x => x ∈ S ∧ x.val < c.val) + cnt (fun x => x ∈ S ∧ c.val < x.val) := by
  have h : cnt (fun x => x ∈ S) = cnt (fun x => x ∈ S ∧ x.val < c.val) +
      cnt (fun x => x ∈ S ∧ ¬ x.val < c.val) := cnt_split _ _
  rw [h]
  congr 1
  have key : ∀ x : Fin n, x ∈ S → ¬ x.val < c.val → c.val < x.val := by
    intro x h1 h2
    rcases Nat.lt_or_ge c.val x.val with h3 | h3
    · exact h3
    · exfalso
      have : x = c := Fin.ext (by omega)
      exact hc (by rw [← this]; exact h1)
  exact cnt_congr (fun x => ⟨fun h => ⟨h.1, key x h.1 h.2⟩,
    fun h => ⟨h.1, Nat.not_lt.mpr (Nat.le_of_lt h.2)⟩⟩)

theorem cnt_split_le (S : Finset (Fin n)) (c : Fin n) :
    cnt (· ∈ S) = cnt (fun x => x ∈ S ∧ x.val ≤ c.val) + cnt (fun x => x ∈ S ∧ c.val < x.val) := by
  have h : cnt (fun x => x ∈ S) = cnt (fun x => x ∈ S ∧ x.val ≤ c.val) +
      cnt (fun x => x ∈ S ∧ ¬ x.val ≤ c.val) := cnt_split _ _
  rw [h]
  congr 1
  exact cnt_congr (fun x => and_congr_right (fun _ => Nat.not_le))

theorem cnt_split3 (S : Finset (Fin n)) (a : ℕ) (c : Fin n) (hac : a ≤ c.val + 1) :
    cnt (· ∈ S) = cnt (fun x => x ∈ S ∧ x.val < a) + cnt (fun x => x ∈ S ∧ a ≤ x.val ∧ x.val ≤ c.val) +
      cnt (fun x => x ∈ S ∧ c.val < x.val) := by
  have h1 := cnt_split_le S c
  have h2 : cnt (fun x => x ∈ S ∧ x.val ≤ c.val) =
      cnt (fun x => (x ∈ S ∧ x.val ≤ c.val) ∧ x.val < a) +
      cnt (fun x => (x ∈ S ∧ x.val ≤ c.val) ∧ ¬ x.val < a) := cnt_split _ _
  have h3 : cnt (fun x => (x ∈ S ∧ x.val ≤ c.val) ∧ x.val < a) = cnt (fun x => x ∈ S ∧ x.val < a) :=
    cnt_congr (fun x => ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, by omega⟩, h3⟩⟩)
  have h4 : cnt (fun x => (x ∈ S ∧ x.val ≤ c.val) ∧ ¬ x.val < a) =
      cnt (fun x => x ∈ S ∧ a ≤ x.val ∧ x.val ≤ c.val) :=
    cnt_congr (fun x => ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, by omega, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h3⟩, by omega⟩⟩)
  omega

/-! ### The count to the right of `c` (Claim 1, second half, and Claim 2) -/

/-- If `c = max (U ∩ D)` is blocked by `Z`, then
`|U ∩ (c, n)| + 1 + k ≤ |V ∩ (c, n)| + |W ∩ (c, n)| + |base(c) ∩ [0, c)|`. -/
theorem right_count {U Z : Finset (Fin n)} (hU : CycIndep U) {c : Fin n} (hcU : c ∈ U) (hcD : E.InD c)
    (hmax : ∀ x ∈ U, E.InD x → x.val ≤ c.val) (hZ : E.Blocks Z U c) :
    cnt (fun x => x ∈ U ∧ c.val < x.val) + 1 + k ≤
      cnt (fun x => x ∈ E.V ∧ c.val < x.val) + cnt (fun x => x ∈ E.W ∧ c.val < x.val) +
      cnt (fun x => x ∈ E.base c ∧ x.val < c.val) := by
  obtain ⟨hZsub, hZk, hZU, hZs, hcn, hZag⟩ := hZ
  have hsv : (cycSucc c).val = c.val + 1 := cycSucc_val_of_lt hcn
  have hcZ : c ∉ Z := fun h => by
    rcases Finset.mem_union.mp (hZsub h) with h' | h'
    · exact hcD.1 h'
    · exact hcD.2 h'
  have hZsplit := cnt_split_lt hcZ
  rw [cnt_mem, hZk] at hZsplit
  have hZleft : cnt (fun x => x ∈ Z ∧ x.val < c.val) = cnt (fun x => x ∈ E.base c ∧ x.val < c.val) :=
    cnt_congr (fun x => ⟨fun ⟨h1, h2⟩ => ⟨(hZag x h2).mp h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(hZag x h2).mpr h1, h2⟩⟩)
  have hd1 : ∀ x : Fin n, (x ∈ U ∧ c.val < x.val) → ¬ x = cycSucc c := by
    intro x h1 h2
    rw [h2] at h1
    exact hU c hcU h1.1
  have hd2 : ∀ x : Fin n, ((x ∈ U ∧ c.val < x.val) ∨ x = cycSucc c) → ¬ (x ∈ Z ∧ c.val < x.val) := by
    intro x h1 h2
    rcases h1 with h1 | h1
    · exact Finset.disjoint_left.mp hZU h2.1 h1.1
    · rw [h1] at h2
      exact hZs h2.1
  have hd3 : ∀ x : Fin n, (x ∈ E.V ∧ c.val < x.val) → ¬ (x ∈ E.W ∧ c.val < x.val) :=
    fun x h1 h2 => E.not_W_of_V h1.1 h2.1
  have e1 : cnt (fun x => (x ∈ U ∧ c.val < x.val) ∨ x = cycSucc c) =
      cnt (fun x => x ∈ U ∧ c.val < x.val) + cnt (fun x => x = cycSucc c) := cnt_or hd1
  have e2 : cnt (fun x => ((x ∈ U ∧ c.val < x.val) ∨ x = cycSucc c) ∨ (x ∈ Z ∧ c.val < x.val)) =
      cnt (fun x => (x ∈ U ∧ c.val < x.val) ∨ x = cycSucc c) + cnt (fun x => x ∈ Z ∧ c.val < x.val) :=
    cnt_or hd2
  have e3 : cnt (fun x => (x ∈ E.V ∧ c.val < x.val) ∨ (x ∈ E.W ∧ c.val < x.val)) =
      cnt (fun x => x ∈ E.V ∧ c.val < x.val) + cnt (fun x => x ∈ E.W ∧ c.val < x.val) := cnt_or hd3
  have hmono : cnt (fun x => ((x ∈ U ∧ c.val < x.val) ∨ x = cycSucc c) ∨ (x ∈ Z ∧ c.val < x.val)) ≤
      cnt (fun x => (x ∈ E.V ∧ c.val < x.val) ∨ (x ∈ E.W ∧ c.val < x.val)) := by
    apply cnt_mono
    intro x hx
    rcases hx with (⟨hxU, hxc⟩ | hx) | ⟨hxZ, hxc⟩
    · rcases E.mem_V_or_W_or_D x with h | h | h
      · exact Or.inl ⟨h, hxc⟩
      · exact Or.inr ⟨h, hxc⟩
      · have := hmax x hxU h
        omega
    · rw [hx]
      rcases E.D_succ hcD with h | h
      · exact Or.inl ⟨h, by omega⟩
      · exact Or.inr ⟨h, by omega⟩
    · rcases Finset.mem_union.mp (hZsub hxZ) with h | h
      · exact Or.inl ⟨h, hxc⟩
      · exact Or.inr ⟨h, hxc⟩
  have h1 : cnt (fun x => x = cycSucc c) = 1 := cnt_eq_one _
  omega

/-! ### Claim 1, first half -/

/-- Claim 1 map: an element of `W` is kept, an element of `D` goes to its gap partner. -/
def toW (x : Fin n) : Fin n :=
  if x ∈ E.W then x else if cycSucc x ∈ E.V then cycPred x else cycSucc x

theorem toW_of_W {x : Fin n} (h : x ∈ E.W) : E.toW x = x := ite_eq_left h

theorem toW_of_A {x : Fin n} (h : x ∉ E.W) (hA : cycSucc x ∈ E.V) : E.toW x = cycPred x := by
  unfold toW
  rw [ite_eq_right h, ite_eq_left hA]

theorem toW_of_B {x : Fin n} (h : x ∉ E.W) (hB : cycSucc x ∉ E.V) : E.toW x = cycSucc x := by
  unfold toW
  rw [ite_eq_right h, ite_eq_right hB]

/-- `toW` is injective on the elements of an independent set outside `V` ((S5)). -/
theorem toW_inj {U : Finset (Fin n)} (hU : CycIndep U) {x y : Fin n} (hx : x ∈ U) (hy : y ∈ U)
    (hxV : x ∉ E.V) (hyV : y ∉ E.V) (h : E.toW x = E.toW y) : x = y := by
  have adj : ∀ a b, a ∈ U → b ∈ U → cycSucc a = b → False := fun a b ha hb hab =>
    hU a ha (hab ▸ hb)
  by_cases hxW : x ∈ E.W <;> by_cases hyW : y ∈ E.W
  · rwa [E.toW_of_W hxW, E.toW_of_W hyW] at h
  · rw [E.toW_of_W hxW] at h
    by_cases hyA : cycSucc y ∈ E.V
    · rw [E.toW_of_A hyW hyA] at h
      exact (adj x y hx hy (by rw [h, cycSucc_cycPred])).elim
    · rw [E.toW_of_B hyW hyA] at h
      exact (adj y x hy hx h.symm).elim
  · rw [E.toW_of_W hyW] at h
    by_cases hxA : cycSucc x ∈ E.V
    · rw [E.toW_of_A hxW hxA] at h
      exact (adj y x hy hx (by rw [← h, cycSucc_cycPred])).elim
    · rw [E.toW_of_B hxW hxA] at h
      exact (adj x y hx hy h).elim
  · have hxD : E.InD x := ⟨hxV, hxW⟩
    have hyD : E.InD y := ⟨hyV, hyW⟩
    by_cases hxA : cycSucc x ∈ E.V <;> by_cases hyA : cycSucc y ∈ E.V
    · rw [E.toW_of_A hxW hxA, E.toW_of_A hyW hyA] at h
      exact cycPred_injective h
    · rw [E.toW_of_A hxW hxA, E.toW_of_B hyW hyA] at h
      exfalso
      have hw : cycPred x ∈ E.W := (E.typeA hxD hxA).1
      have h1 : E.InD (cycPred (cycPred x)) := by
        rw [h, cycPred_cycSucc]
        exact hyD
      have h2 : E.InD (cycSucc (cycPred x)) := by
        rw [cycSucc_cycPred]
        exact hxD
      exact E.W_nbrs hw h1 h2
    · rw [E.toW_of_B hxW hxA, E.toW_of_A hyW hyA] at h
      exfalso
      have hw : cycPred y ∈ E.W := (E.typeA hyD hyA).1
      have h1 : E.InD (cycPred (cycPred y)) := by
        rw [← h, cycPred_cycSucc]
        exact hxD
      have h2 : E.InD (cycSucc (cycPred y)) := by
        rw [cycSucc_cycPred]
        exact hyD
      exact E.W_nbrs hw h1 h2
    · rw [E.toW_of_B hxW hxA, E.toW_of_B hyW hyA] at h
      exact cycSucc_injective h

/-- Claim 1, first half: if `c ∈ D` has type A and `U` has no element of `V` in `[0, c)`, then
`|U ∩ [0, c]| ≤ |W ∩ [0, c]|`. -/
theorem claim1_left {U : Finset (Fin n)} (hU : CycIndep U) {c : Fin n} (hcD : E.InD c)
    (hA : cycSucc c ∈ E.V) (hUV : ∀ x ∈ U, x.val < c.val → x ∉ E.V) :
    cnt (fun x => x ∈ U ∧ x.val ≤ c.val) ≤ cnt (fun x => x ∈ E.W ∧ x.val ≤ c.val) := by
  have hnotV : ∀ x, x ∈ U ∧ x.val ≤ c.val → x ∉ E.V := by
    rintro x ⟨hxU, hxc⟩
    rcases Nat.lt_or_ge x.val c.val with h | h
    · exact hUV x hxU h
    · rw [show x = c from Fin.ext (by omega)]
      exact hcD.1
  refine cnt_le_of_inj E.toW ?_ ?_
  · intro x hx
    obtain ⟨hxU, hxc⟩ := hx
    have hxV := hnotV x ⟨hxU, hxc⟩
    by_cases hxW : x ∈ E.W
    · rw [E.toW_of_W hxW]
      exact ⟨hxW, hxc⟩
    · have hxD : E.InD x := ⟨hxV, hxW⟩
      by_cases hxA : cycSucc x ∈ E.V
      · rw [E.toW_of_A hxW hxA]
        have hv := E.typeA_vals hxD hxA
        exact ⟨(E.typeA hxD hxA).1, by omega⟩
      · rw [E.toW_of_B hxW hxA]
        have hxc' : x.val < c.val := by
          rcases Nat.lt_or_ge x.val c.val with h | h
          · exact h
          · exfalso
            rw [show x = c from Fin.ext (by omega)] at hxA
            exact hxA hA
        have hs : (cycSucc x).val = x.val + 1 := cycSucc_val_of_lt (by have := c.isLt; omega)
        exact ⟨(E.typeB hxD hxA).2, by omega⟩
  · intro x y hx hy hxy
    exact E.toW_inj hU hx.1 hy.1 (hnotV x hx) (hnotV y hy) hxy

/-! ### Claim 3 -/

/-- Claim 3 map: an element of `V` is kept, an element of `D` goes to its neighbour in `V`. -/
def toV (x : Fin n) : Fin n :=
  if x ∈ E.V then x else if cycSucc x ∈ E.V then cycSucc x else cycPred x

theorem toV_of_V {x : Fin n} (h : x ∈ E.V) : E.toV x = x := ite_eq_left h

theorem toV_of_A {x : Fin n} (h : x ∉ E.V) (hA : cycSucc x ∈ E.V) : E.toV x = cycSucc x := by
  unfold toV
  rw [ite_eq_right h, ite_eq_left hA]

theorem toV_of_B {x : Fin n} (h : x ∉ E.V) (hB : cycSucc x ∉ E.V) : E.toV x = cycPred x := by
  unfold toV
  rw [ite_eq_right h, ite_eq_right hB]

/-- `v` is a singleton (an element of `V` with both neighbours in `D`) whose two neighbours lie in `U ∩ [a, c]`.
These are the singletons counted by the note's `t([a, c])`. -/
def IsT (U : Finset (Fin n)) (a : ℕ) (c : Fin n) (v : Fin n) : Prop :=
  v ∈ E.V ∧ E.InD (cycPred v) ∧ E.InD (cycSucc v) ∧ cycPred v ∈ U ∧ cycSucc v ∈ U ∧
    a ≤ (cycPred v).val ∧ (cycPred v).val ≤ c.val ∧ a ≤ (cycSucc v).val ∧ (cycSucc v).val ≤ c.val

/-- Claim 3: let `c ∈ D` have type B, let `U` have no element of `W` in `[0, c)`, and let `a` not be an element
of `D` of type B. Then `|U ∩ [a, c]| ≤ |V ∩ [a, c]| + t([a, c])`. -/
theorem claim3 {U : Finset (Fin n)} (hU : CycIndep U) {c : Fin n} (hcD : E.InD c) (hB : cycSucc c ∉ E.V)
    (a : ℕ) (ha : ∀ y : Fin n, y.val = a → ¬ (E.InD y ∧ cycSucc y ∉ E.V))
    (hUW : ∀ x ∈ U, x.val < c.val → x ∉ E.W) :
    cnt (fun x => x ∈ U ∧ a ≤ x.val ∧ x.val ≤ c.val) ≤
      cnt (fun x => x ∈ E.V ∧ a ≤ x.val ∧ x.val ≤ c.val) + cnt (E.IsT U a c) := by
  have adj : ∀ p q, p ∈ U → q ∈ U → cycSucc p = q → False := fun p q hp hq hpq =>
    hU p hp (hpq ▸ hq)
  have hnotW : ∀ x, x ∈ U ∧ a ≤ x.val ∧ x.val ≤ c.val → x ∉ E.W := by
    rintro x ⟨hxU, -, hxc⟩
    rcases Nat.lt_or_ge x.val c.val with h | h
    · exact hUW x hxU h
    · rw [show x = c from Fin.ext (by omega)]
      exact hcD.2
  have hsplit : cnt (fun x => x ∈ U ∧ a ≤ x.val ∧ x.val ≤ c.val) =
      cnt (fun x => (x ∈ U ∧ a ≤ x.val ∧ x.val ≤ c.val) ∧
        (E.InD x ∧ cycSucc x ∉ E.V ∧ E.IsT U a c (cycPred x))) +
      cnt (fun x => (x ∈ U ∧ a ≤ x.val ∧ x.val ≤ c.val) ∧
        ¬ (E.InD x ∧ cycSucc x ∉ E.V ∧ E.IsT U a c (cycPred x))) := cnt_split _ _
  have h2 : cnt (fun x => (x ∈ U ∧ a ≤ x.val ∧ x.val ≤ c.val) ∧
      (E.InD x ∧ cycSucc x ∉ E.V ∧ E.IsT U a c (cycPred x))) ≤ cnt (E.IsT U a c) :=
    cnt_le_of_inj cycPred (fun x hx => hx.2.2.2) (fun x y _ _ h => cycPred_injective h)
  have h1 : cnt (fun x => (x ∈ U ∧ a ≤ x.val ∧ x.val ≤ c.val) ∧
      ¬ (E.InD x ∧ cycSucc x ∉ E.V ∧ E.IsT U a c (cycPred x))) ≤
      cnt (fun x => x ∈ E.V ∧ a ≤ x.val ∧ x.val ≤ c.val) := by
    refine cnt_le_of_inj E.toV ?_ ?_
    · intro x hx
      obtain ⟨⟨hxU, hxa, hxc⟩, -⟩ := hx
      have hxW := hnotW x ⟨hxU, hxa, hxc⟩
      by_cases hxV : x ∈ E.V
      · rw [E.toV_of_V hxV]
        exact ⟨hxV, hxa, hxc⟩
      · have hxD : E.InD x := ⟨hxV, hxW⟩
        by_cases hxA : cycSucc x ∈ E.V
        · rw [E.toV_of_A hxV hxA]
          have hxc' : x.val < c.val := by
            rcases Nat.lt_or_ge x.val c.val with h | h
            · exact h
            · exfalso
              rw [show x = c from Fin.ext (by omega)] at hxA
              exact hB hxA
          have hs : (cycSucc x).val = x.val + 1 := cycSucc_val_of_lt (by have := c.isLt; omega)
          exact ⟨hxA, by omega, by omega⟩
        · rw [E.toV_of_B hxV hxA]
          have hxa' : a < x.val := by
            rcases Nat.lt_or_ge a x.val with h | h
            · exact h
            · exfalso
              exact ha x (by omega) ⟨hxD, hxA⟩
          have hp := E.typeB_val hxD
          exact ⟨(E.typeB hxD hxA).1, by omega, by omega⟩
    · intro x y hx hy hxy
      obtain ⟨⟨hxU, hxa, hxc⟩, hxn⟩ := hx
      obtain ⟨⟨hyU, hya, hyc⟩, hyn⟩ := hy
      have hxW := hnotW x ⟨hxU, hxa, hxc⟩
      have hyW := hnotW y ⟨hyU, hya, hyc⟩
      by_cases hxV : x ∈ E.V <;> by_cases hyV : y ∈ E.V
      · rwa [E.toV_of_V hxV, E.toV_of_V hyV] at hxy
      · rw [E.toV_of_V hxV] at hxy
        by_cases hyA : cycSucc y ∈ E.V
        · rw [E.toV_of_A hyV hyA] at hxy
          exact (adj y x hyU hxU hxy.symm).elim
        · rw [E.toV_of_B hyV hyA] at hxy
          exact (adj x y hxU hyU (by rw [hxy, cycSucc_cycPred])).elim
      · rw [E.toV_of_V hyV] at hxy
        by_cases hxA : cycSucc x ∈ E.V
        · rw [E.toV_of_A hxV hxA] at hxy
          exact (adj x y hxU hyU hxy).elim
        · rw [E.toV_of_B hxV hxA] at hxy
          exact (adj y x hyU hxU (by rw [← hxy, cycSucc_cycPred])).elim
      · have hxD : E.InD x := ⟨hxV, hxW⟩
        have hyD : E.InD y := ⟨hyV, hyW⟩
        by_cases hxA : cycSucc x ∈ E.V <;> by_cases hyA : cycSucc y ∈ E.V
        · rw [E.toV_of_A hxV hxA, E.toV_of_A hyV hyA] at hxy
          exact cycSucc_injective hxy
        · rw [E.toV_of_A hxV hxA, E.toV_of_B hyV hyA] at hxy
          -- `x + 1 = y - 1 =: v` is a singleton counted by `t([a, c])`
          exfalso
          apply hyn
          refine ⟨hyD, hyA, ?_⟩
          rw [← hxy]
          unfold IsT
          refine ⟨hxA, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [cycPred_cycSucc]; exact hxD
          · rw [hxy, cycSucc_cycPred]; exact hyD
          · rw [cycPred_cycSucc]; exact hxU
          · rw [hxy, cycSucc_cycPred]; exact hyU
          · rw [cycPred_cycSucc]; exact hxa
          · rw [cycPred_cycSucc]; exact hxc
          · rw [hxy, cycSucc_cycPred]; exact hya
          · rw [hxy, cycSucc_cycPred]; exact hyc
        · rw [E.toV_of_B hxV hxA, E.toV_of_A hyV hyA] at hxy
          exfalso
          apply hxn
          refine ⟨hxD, hxA, ?_⟩
          rw [hxy]
          unfold IsT
          refine ⟨hyA, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [cycPred_cycSucc]; exact hyD
          · rw [← hxy, cycSucc_cycPred]; exact hxD
          · rw [cycPred_cycSucc]; exact hyU
          · rw [← hxy, cycSucc_cycPred]; exact hxU
          · rw [cycPred_cycSucc]; exact hya
          · rw [cycPred_cycSucc]; exact hyc
          · rw [← hxy, cycSucc_cycPred]; exact hxa
          · rw [← hxy, cycSucc_cycPred]; exact hxc
        · rw [E.toV_of_B hxV hxA, E.toV_of_B hyV hyA] at hxy
          exact cycPred_injective hxy
  omega

/-! ### Claim 4 -/

/-- Claim 4: for `c ∈ D`, `|D ∩ [0, c)| ≤ |V ∩ [0, c)| - 1`. (The note applies it to `c = c*`, of type A;
the injection `dStart` (the note's `π`) misses `dStart c` for either type.) -/
theorem claim4 {c : Fin n} (hcD : E.InD c) :
    cnt (fun x => E.InD x ∧ x.val < c.val) + 1 ≤ cnt (fun x => x ∈ E.V ∧ x.val < c.val) := by
  have hsplit : cnt (fun x => x ∈ E.V ∧ x.val < c.val) =
      cnt (fun x => (x ∈ E.V ∧ x.val < c.val) ∧ x = E.dStart c) +
      cnt (fun x => (x ∈ E.V ∧ x.val < c.val) ∧ ¬ x = E.dStart c) := cnt_split _ _
  have h1 : 1 ≤ cnt (fun x => (x ∈ E.V ∧ x.val < c.val) ∧ x = E.dStart c) :=
    one_le_cnt (y := E.dStart c) ⟨⟨E.dStart_mem hcD, E.dStart_val_lt hcD⟩, rfl⟩
  have h2 : cnt (fun x => E.InD x ∧ x.val < c.val) ≤
      cnt (fun x => (x ∈ E.V ∧ x.val < c.val) ∧ ¬ x = E.dStart c) := by
    refine cnt_le_of_inj E.dStart ?_ ?_
    · intro x hx
      obtain ⟨hxD, hxc⟩ := hx
      refine ⟨⟨E.dStart_mem hxD, ?_⟩, fun h => ?_⟩
      · have := E.dStart_val_lt hxD
        omega
      · have := E.dStart_inj hxD hcD h
        rw [this] at hxc
        omega
    · intro x y hx hy h
      exact E.dStart_inj hx.1 hy.1 h
  omega

/-! ### Lemma 3.1 -/

theorem isT_val_pos {U : Finset (Fin n)} {a : ℕ} {c v : Fin n} (hc : c.val + 1 < n)
    (h : E.IsT U a c v) : 0 < v.val ∧ (cycPred v).val = v.val - 1 ∧ (cycSucc v).val = v.val + 1 := by
  unfold IsT at h
  obtain ⟨-, -, h3, -, -, -, h7, -, -⟩ := h
  have hv0 : 0 < v.val := by
    rcases Nat.eq_zero_or_pos v.val with h0 | h0
    · have := cycPred_val_of_zero h0
      omega
    · exact h0
  have hp : (cycPred v).val = v.val - 1 := cycPred_val_of_pos hv0
  have hvn : v.val + 1 < n := by
    by_contra hvn
    have h0 : (cycSucc v).val = 0 := cycSucc_val_of_eq (by have := v.isLt; omega)
    have hz : cycSucc v = E.z := E.eq_z h0
    rw [hz] at h3
    exact h3.1 E.z_mem
  exact ⟨hv0, hp, cycSucc_val_of_lt hvn⟩

theorem isT_mono {U : Finset (Fin n)} {a a' : ℕ} {c v : Fin n} (haa : a' ≤ a) (h : E.IsT U a c v) :
    E.IsT U a' c v := by
  unfold IsT at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, le_trans haa h6, h7, le_trans haa h8, h9⟩

/-- Lemma 3.1 (in the abstract form): if `U` is a vertex of `SG(n,k)` that meets `D`, then some element of
`U ∩ D` is not blocked for `U`. -/
theorem key {U : Finset (Fin n)} (hU : CycIndep U) (hUk : U.card = k) {c₀ : Fin n} (hc₀U : c₀ ∈ U)
    (hc₀D : E.InD c₀) : ∃ c ∈ U, E.InD c ∧ ¬ ∃ Z, E.Blocks Z U c := by
  by_contra hcon
  have hB : ∀ c ∈ U, E.InD c → ∃ Z, E.Blocks Z U c := fun c hc hcD => by
    by_contra h
    exact hcon ⟨c, hc, hcD, h⟩
  -- `c₁ = max (U ∩ D)`
  obtain ⟨c₁, hc₁U, hc₁D, hmax⟩ : ∃ c₁ ∈ U, E.InD c₁ ∧ ∀ x ∈ U, E.InD x → x.val ≤ c₁.val := by
    classical
    have hne : (U.filter E.InD).Nonempty := ⟨c₀, Finset.mem_filter.mpr ⟨hc₀U, hc₀D⟩⟩
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ((U.filter E.InD).max'_mem hne)
    exact ⟨_, h1, h2, fun x hx hxD =>
      Fin.le_def.mp ((U.filter E.InD).le_max' x (Finset.mem_filter.mpr ⟨hx, hxD⟩))⟩
  obtain ⟨Z₁, hZ₁⟩ := hB c₁ hc₁U hc₁D
  have hc₁n : c₁.val + 1 < n := hZ₁.2.2.2.2.1
  have hR := E.right_count hU hc₁U hc₁D hmax hZ₁
  have hUk' : cnt (· ∈ U) = k := by rw [cnt_mem, hUk]
  have hVk' : cnt (· ∈ E.V) = k := by rw [cnt_mem, E.cardV]
  have hWk' : cnt (· ∈ E.W) = k := by rw [cnt_mem, E.cardW]
  have sU := cnt_split_le U c₁
  by_cases hA : cycSucc c₁ ∈ E.V
  · -- Claim 1: `c₁` does not have type A
    rw [E.base_of_A hA] at hR
    have hUV : ∀ x ∈ U, x.val < c₁.val → x ∉ E.V := fun x hx hxc => by
      have := E.blocks_not_mem hZ₁ hx hxc
      rwa [E.base_of_A hA] at this
    have hL := E.claim1_left hU hc₁D hA hUV
    have sW := cnt_split_le E.W c₁
    have sV := cnt_split_lt hc₁D.1
    omega
  · -- `c₁` has type B; Claim 2
    rw [E.base_of_B hA] at hR
    have sW := cnt_split_lt hc₁D.2
    have sV := cnt_split_le E.V c₁
    have hUW : ∀ x ∈ U, x.val < c₁.val → x ∉ E.W := fun x hx hxc => by
      have := E.blocks_not_mem hZ₁ hx hxc
      rwa [E.base_of_B hA] at this
    -- Claim 3 with `a = 0` gives a counted singleton
    have ha0 : ∀ y : Fin n, y.val = 0 → ¬ (E.InD y ∧ cycSucc y ∉ E.V) := fun y hy h => by
      rw [E.eq_z hy] at h
      exact h.1.1 E.z_mem
    have hC0 := E.claim3 hU hc₁D hA 0 ha0 hUW
    have eU0 : cnt (fun x => x ∈ U ∧ 0 ≤ x.val ∧ x.val ≤ c₁.val) = cnt (fun x => x ∈ U ∧ x.val ≤ c₁.val) :=
      cnt_congr (fun x => ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, Nat.zero_le _, h3⟩⟩)
    have eV0 : cnt (fun x => x ∈ E.V ∧ 0 ≤ x.val ∧ x.val ≤ c₁.val) =
        cnt (fun x => x ∈ E.V ∧ x.val ≤ c₁.val) :=
      cnt_congr (fun x => ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, Nat.zero_le _, h3⟩⟩)
    have hT : 1 ≤ cnt (E.IsT U 0 c₁) := by omega
    -- `v*` = the largest counted singleton, `c* = v* - 1`
    obtain ⟨vs, hvs, hvsmax⟩ : ∃ vs, E.IsT U 0 c₁ vs ∧ ∀ v, E.IsT U 0 c₁ v → v.val ≤ vs.val := by
      classical
      obtain ⟨v₀, hv₀⟩ := exists_of_one_le_cnt hT
      have hne : (Finset.univ.filter (E.IsT U 0 c₁)).Nonempty :=
        ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀⟩⟩
      refine ⟨_, (Finset.mem_filter.mp ((Finset.univ.filter (E.IsT U 0 c₁)).max'_mem hne)).2,
        fun v hv => Fin.le_def.mp ((Finset.univ.filter (E.IsT U 0 c₁)).le_max' v
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩))⟩
    obtain ⟨hvs0, hpv, hsv⟩ := E.isT_val_pos hc₁n hvs
    have hvsU : cycPred vs ∈ U ∧ E.InD (cycPred vs) ∧ (cycSucc vs).val ≤ c₁.val ∧ vs ∈ E.V := by
      unfold IsT at hvs
      exact ⟨hvs.2.2.2.1, hvs.2.1, hvs.2.2.2.2.2.2.2.2, hvs.1⟩
    obtain ⟨hcsU, hcsD, hsc, hvsV⟩ := hvsU
    -- `c* := cycPred vs` has type A and lies before `c₁`
    have hcsA : cycSucc (cycPred vs) ∈ E.V := by
      rw [cycSucc_cycPred]
      exact hvsV
    obtain ⟨Zs, hZs⟩ := hB (cycPred vs) hcsU hcsD
    have hUVs : ∀ x ∈ U, x.val < (cycPred vs).val → x ∉ E.V := fun x hx hxc => by
      have := E.blocks_not_mem hZs hx hxc
      rwa [E.base_of_A hcsA] at this
    -- `U ∩ [0, c*) ⊆ D`, and Claim 4
    have hUD : cnt (fun x => x ∈ U ∧ x.val < (cycPred vs).val) ≤
        cnt (fun x => E.InD x ∧ x.val < (cycPred vs).val) :=
      cnt_mono (fun x ⟨hxU, hxc⟩ => ⟨⟨hUVs x hxU hxc, hUW x hxU (by omega)⟩, hxc⟩)
    have hC4 := E.claim4 hcsD
    -- Claim 3 with `a = c*`: only `v*` is counted
    have has : ∀ y : Fin n, y.val = (cycPred vs).val → ¬ (E.InD y ∧ cycSucc y ∉ E.V) := fun y hy h => by
      rw [show y = cycPred vs from Fin.ext hy] at h
      exact h.2 hcsA
    have hCs := E.claim3 hU hc₁D hA (cycPred vs).val has hUW
    have hT1 : cnt (E.IsT U (cycPred vs).val c₁) ≤ 1 := by
      refine cnt_le_one (y := vs) (fun v hv => ?_)
      obtain ⟨hv0, hpv', hsv'⟩ := E.isT_val_pos hc₁n hv
      have hle := hvsmax v (E.isT_mono (Nat.zero_le _) hv)
      have hge : (cycPred vs).val ≤ (cycPred v).val := by
        unfold IsT at hv
        exact hv.2.2.2.2.2.1
      exact Fin.ext (by omega)
    have s3U := cnt_split3 U (cycPred vs).val c₁ (by omega)
    have s3V := cnt_split3 E.V (cycPred vs).val c₁ (by omega)
    omega

end Edge

end SGCrit
