import SGCrit.Shape.Word
import SGCrit.Gen

/-!
# Kernel-checked star colourings for words

For an interlacing edge `VW` with the word `a` the positions of `V ∪ W` belong alternately to `V` and to `W`. So the word determines the
pair `{V, W}`: with `rk a i` the number of positions of `V ∪ W` before `i`, one end consists of the positions of even rank and the other
one of the positions of odd rank (`side_of_word`; masks `evm`, `odm`).

A star certificate for the word `a` gives, for every colour, a position `x` (the centre) and a list `E` of exceptions (masks of vertices).
The class of this colour consists of the vertices that contain `x` and meet all exceptions, and of the exceptions. It is independent in
`SG(n,k) - VW` if any two exceptions meet or are the two ends `V`, `W` (`classOK`). If every vertex lies in some class, this gives a proper
colouring (`colorable_of_classes`). The check is fast in the kernel, because the vertices are handled all at once: `incid x VL` is the
number whose binary digits say which vertices of the list `VL` contain the position `x`, and the classes are computed from these numbers
with bitwise operations (`hit`, `inter`, `classBits`). `good_of_scerts` turns a successful check into `Good m a` for the words of a list of
certificates.
-/

namespace SGCrit.Shape

variable {n k : ℕ}

/-! ### The two ends of an interlacing edge with a given word -/

/-- The number of positions of `V ∪ W` before the position `i`, for the word `a`. -/
def rk : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: a, i => if i ≤ x then i else x + rk a (i - x - 1)

theorem rk_succ (a : List ℕ) (i : ℕ) : rk a (i + 1) = rk a i + (if bit a i = true then 1 else 0) := by
  induction a generalizing i with
  | nil => rfl
  | cons x a ih =>
    rcases Nat.lt_trichotomy i x with h | h | h
    · rw [bit_lt h, rk, rk, ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left rfl]
    · rw [h, bit_eq, rk, rk, ite_eq_right (by omega), ite_eq_left le_rfl, ite_eq_right Bool.false_ne_true]
      have h1 : rk a (x + 1 - x - 1) = 0 := by
        rw [show x + 1 - x - 1 = 0 by omega]
        cases a with
        | nil => rfl
        | cons y a => rw [rk, ite_eq_left (Nat.zero_le y)]
      omega
    · obtain ⟨j, rfl⟩ : ∃ j, i = x + 1 + j := ⟨i - x - 1, by omega⟩
      rw [bit_gt, rk, rk, ite_eq_right (by omega), ite_eq_right (by omega), show x + 1 + j + 1 - x - 1 = j + 1 by omega,
        show x + 1 + j - x - 1 = j by omega, ih]
      omega

/-- The positions of `V ∪ W` belong alternately to `V` and to `W`: for one `s`, a position belongs to `V` if and only if the parity of its
rank is `s` (`true` for even). -/
theorem side_of_word {V W : SGVert n k} {a : List ℕ} (hd : Disjoint V.1 W.1) (hil : Interlacing V.1 W.1)
    (hb : ∀ i : Fin n, (i ∈ V.1 ∨ i ∈ W.1) ↔ bit a i.val = true) :
    ∃ s : Bool, ∀ i : Fin n, (i ∈ V.1 ∨ i ∈ W.1) → (i ∈ V.1 ↔ decide (rk a i.val % 2 = 0) = s) := by
  classical
  have key : ∀ j, j ≤ n → ∃ s : Bool, (∀ i : Fin n, i.val < j → (i ∈ V.1 ∨ i ∈ W.1) →
      (i ∈ V.1 ↔ decide (rk a i.val % 2 = 0) = s)) ∧
      ((∀ i : Fin n, i.val < j → ¬ (i ∈ V.1 ∨ i ∈ W.1)) ∨ ∃ p : Fin n, p.val < j ∧ (p ∈ V.1 ∨ p ∈ W.1) ∧
        (∀ t : Fin n, p.val < t.val → t.val < j → ¬ (t ∈ V.1 ∨ t ∈ W.1)) ∧ rk a j = rk a p.val + 1) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨true, fun i hi => absurd hi (Nat.not_lt_zero _), Or.inl fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ j ih =>
      intro hj
      obtain ⟨s, h1, h2⟩ := ih (by omega)
      obtain ⟨q, hq⟩ : ∃ q : Fin n, q.val = j := ⟨⟨j, by omega⟩, rfl⟩
      have hcase : ∀ i : Fin n, i.val < j + 1 → i.val < j ∨ i = q := fun i hi => by
        rcases Nat.lt_or_ge i.val j with h | h
        · exact Or.inl h
        · exact Or.inr (Fin.ext (by omega))
      have hr := rk_succ a j
      by_cases hqT : q ∈ V.1 ∨ q ∈ W.1
      · have hbq : bit a j = true := by rw [← hq]; exact (hb q).mp hqT
        rw [hbq, ite_eq_left rfl] at hr
        have hlast : ∃ p : Fin n, p.val < j + 1 ∧ (p ∈ V.1 ∨ p ∈ W.1) ∧
            (∀ t : Fin n, p.val < t.val → t.val < j + 1 → ¬ (t ∈ V.1 ∨ t ∈ W.1)) ∧ rk a (j + 1) = rk a p.val + 1 :=
          ⟨q, by omega, hqT, fun t h3 h4 => by omega, by rw [hq]; exact hr⟩
        rcases h2 with h2 | ⟨p, hp1, hp2, hp3, hp4⟩
        · -- the first position of `V ∪ W`
          refine ⟨if q ∈ V.1 then decide (rk a q.val % 2 = 0) else !decide (rk a q.val % 2 = 0), ?_, Or.inr hlast⟩
          intro i hi hiT
          rcases hcase i hi with h | h
          · exact absurd hiT (h2 i h)
          · rw [h]
            by_cases hqV : q ∈ V.1
            · rw [ite_eq_left hqV]
              exact ⟨fun _ => rfl, fun _ => hqV⟩
            · rw [ite_eq_right hqV]
              refine ⟨fun h3 => absurd h3 hqV, fun h3 => ?_⟩
              cases hx : decide (rk a q.val % 2 = 0) <;> rw [hx] at h3 <;> cases h3
        · -- `p` is the previous position of `V ∪ W`
          refine ⟨s, ?_, Or.inr hlast⟩
          intro i hi hiT
          rcases hcase i hi with h | h
          · exact h1 i h hiT
          · rw [h]
            have hpq : p ≠ q := fun e => by
              rw [e] at hp1
              omega
            have halt := hil.alt (p := p) (q := q) (Finset.mem_union.mpr hqT) hpq (fun t ht1 ht2 => by
              have ht := t.isLt
              rw [fwd_eq] at ht1 ht2
              rw [fwd_eq] at ht2
              rw [Finset.mem_union]
              refine hp3 t ?_ ?_ <;> split_ifs at ht1 ht2 <;> omega)
            have h3 := h1 p hp1 hp2
            have h4 : decide (rk a q.val % 2 = 0) = !decide (rk a p.val % 2 = 0) := by
              rw [hq, hp4]
              rcases Nat.mod_two_eq_zero_or_one (rk a p.val) with h5 | h5
              · rw [decide_eq_true h5, decide_eq_false (show ¬ (rk a p.val + 1) % 2 = 0 by omega)]
                rfl
              · rw [decide_eq_true (show (rk a p.val + 1) % 2 = 0 by omega), decide_eq_false (show ¬ rk a p.val % 2 = 0 by omega)]
                rfl
            rw [h4]
            constructor
            · intro hqV
              have hpV : p ∉ V.1 := fun hpV => Finset.disjoint_left.mp hd hqV (halt.1 hpV)
              have h5 : ¬ decide (rk a p.val % 2 = 0) = s := fun h5 => hpV (h3.mpr h5)
              revert h5
              cases decide (rk a p.val % 2 = 0) <;> cases s <;> decide
            · intro h5
              have hpV : p ∉ V.1 := fun hpV => by
                have h6 := h3.mp hpV
                rw [h6] at h5
                revert h5
                cases s <;> decide
              exact halt.2 (hp2.resolve_left hpV)
      · have hbq : bit a j = false := by
          rw [← hq]
          exact Bool.eq_false_iff.mpr (fun h => hqT ((hb q).mpr h))
        rw [hbq, ite_eq_right Bool.false_ne_true, Nat.add_zero] at hr
        refine ⟨s, ?_, ?_⟩
        · intro i hi hiT
          rcases hcase i hi with h | h
          · exact h1 i h hiT
          · rw [h] at hiT
            exact absurd hiT hqT
        · rcases h2 with h2 | ⟨p, hp1, hp2, hp3, hp4⟩
          · refine Or.inl fun i hi => ?_
            rcases hcase i hi with h | h
            · exact h2 i h
            · rw [h]
              exact hqT
          · refine Or.inr ⟨p, by omega, hp2, fun t h3 h4 => ?_, by rw [hr]; exact hp4⟩
            rcases hcase t h4 with h | h
            · exact hp3 t h3 h
            · rw [h]
              exact hqT
  obtain ⟨s, h1, -⟩ := key n le_rfl
  exact ⟨s, fun i => h1 i i.isLt⟩

/-! ### Masks -/

/-- The mask of the positions below `n` with the property `p`. -/
def maskOf (n : ℕ) (p : ℕ → Bool) : ℕ := (List.range n).foldr (fun i acc => if p i = true then 2 ^ i ||| acc else acc) 0

theorem testBit_maskOf_aux (p : ℕ → Bool) (l : List ℕ) (j : ℕ) :
    (l.foldr (fun i acc => if p i = true then 2 ^ i ||| acc else acc) 0).testBit j = true ↔ j ∈ l ∧ p j = true := by
  induction l with
  | nil => simp [Nat.zero_testBit]
  | cons a l ih =>
    rw [List.foldr_cons]
    by_cases ha : p a = true
    · rw [ite_eq_left ha, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, ih, List.mem_cons]
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · rw [← h]
          exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨h | h, h2⟩
        · exact Or.inl h.symm
        · exact Or.inr ⟨h, h2⟩
    · rw [ite_eq_right ha, ih, List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨Or.inr h1, h2⟩
      · rintro ⟨h | h, h2⟩
        · rw [h] at h2
          exact absurd h2 ha
        · exact ⟨h, h2⟩

theorem toMask_eq_maskOf {S : Finset (Fin n)} {p : ℕ → Bool} (h : ∀ i : Fin n, i ∈ S ↔ p i.val = true) :
    toMask S = maskOf n p := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Bool.eq_iff_iff, testBit_toMask]
  unfold maskOf
  rw [testBit_maskOf_aux, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.isLt, (h i).mp hi⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨j, h1⟩, (h ⟨j, h1⟩).mpr h2, rfl⟩

/-- The mask of the positions of even rank. -/
def evm (n : ℕ) (a : List ℕ) : ℕ := maskOf n (fun i => bit a i && Nat.beq (rk a i % 2) 0)

/-- The mask of the positions of odd rank. -/
def odm (n : ℕ) (a : List ℕ) : ℕ := maskOf n (fun i => bit a i && Nat.beq (rk a i % 2) 1)

theorem masks_of_word {V W : SGVert n k} {a : List ℕ} (hd : Disjoint V.1 W.1) (hil : Interlacing V.1 W.1)
    (hb : ∀ i : Fin n, (i ∈ V.1 ∨ i ∈ W.1) ↔ bit a i.val = true) :
    (toMask V.1 = evm n a ∧ toMask W.1 = odm n a) ∨ (toMask V.1 = odm n a ∧ toMask W.1 = evm n a) := by
  obtain ⟨s, hs⟩ := side_of_word hd hil hb
  have hW : ∀ i : Fin n, i ∈ W.1 ↔ bit a i.val = true ∧ ¬ i ∈ V.1 := fun i =>
    ⟨fun h => ⟨(hb i).mp (Or.inr h), fun h' => Finset.disjoint_left.mp hd h' h⟩, fun h => ((hb i).mpr h.1).resolve_left h.2⟩
  have hV : ∀ i : Fin n, i ∈ V.1 ↔ bit a i.val = true ∧ decide (rk a i.val % 2 = 0) = s := fun i =>
    ⟨fun h => ⟨(hb i).mp (Or.inl h), (hs i (Or.inl h)).mp h⟩, fun h => (hs i ((hb i).mpr h.1)).mpr h.2⟩
  have e0 : ∀ r : ℕ, Nat.beq (r % 2) 0 = decide (r % 2 = 0) := fun r => by
    rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
  have e1 : ∀ r : ℕ, Nat.beq (r % 2) 1 = !decide (r % 2 = 0) := fun r => by
    rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
  cases s with
  | true =>
    refine Or.inl ⟨toMask_eq_maskOf fun i => ?_, toMask_eq_maskOf fun i => ?_⟩
    · rw [hV i, Bool.and_eq_true, e0]
    · rw [hW i, hV i, Bool.and_eq_true, e1]
      cases bit a i.val <;> cases decide (rk a i.val % 2 = 0) <;> simp
  | false =>
    refine Or.inr ⟨toMask_eq_maskOf fun i => ?_, toMask_eq_maskOf fun i => ?_⟩
    · rw [hV i, Bool.and_eq_true, e1]
      cases bit a i.val <;> cases decide (rk a i.val % 2 = 0) <;> simp
    · rw [hW i, hV i, Bool.and_eq_true, e0]
      cases bit a i.val <;> cases decide (rk a i.val % 2 = 0) <;> simp

/-! ### Incidence numbers -/

/-- The binary digit `j` of `incid x l` says whether the entry `j` of `l` (a mask) contains the position `x`. -/
def incid (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | m :: l => (if m.testBit x = true then 1 else 0) + 2 * incid x l

theorem testBit_incid {x : ℕ} : ∀ {l : List ℕ} {j m : ℕ}, l[j]? = some m → (incid x l).testBit j = m.testBit x
  | [], _, _, h => by cases h
  | a :: l, 0, m, h => by
    have e : a = m := Option.some.inj h
    rw [incid, e, Nat.testBit_zero]
    cases hb : m.testBit x
    · rw [ite_eq_right Bool.false_ne_true]
      exact decide_eq_false (by omega)
    · rw [ite_eq_left rfl]
      exact decide_eq_true (by omega)
  | a :: l, j + 1, m, h => by
    have h' : l[j]? = some m := h
    have e : ((if a.testBit x = true then 1 else 0) + 2 * incid x l) / 2 = incid x l := by
      split_ifs <;> omega
    rw [incid, Nat.testBit_add_one, e]
    exact testBit_incid h'

/-- The incidence numbers of the positions `0, …, n - 1`. -/
def table (n : ℕ) (VL : List ℕ) : List ℕ := (List.range n).map (fun x => incid x VL)

theorem getElem?_table {n x I : ℕ} {VL : List ℕ} (h : (table n VL)[x]? = some I) : x < n ∧ I = incid x VL := by
  unfold table at h
  rw [List.getElem?_map] at h
  by_cases hx : x < n
  · rw [List.getElem?_range hx] at h
    exact ⟨hx, (Option.some.inj h).symm⟩
  · rw [List.getElem?_eq_none (by rw [List.length_range]; omega)] at h
    cases h

/-- The entries that meet the mask `p`: the bitwise `or` of the incidence numbers of the positions in `p`. -/
def hit : List ℕ → ℕ → ℕ
  | [], _ => 0
  | I :: t, p => if p % 2 = 1 then I ||| hit t (p / 2) else hit t (p / 2)

/-- The entries (within `u`) that contain the mask `p`: the bitwise `and` of the incidence numbers of the positions in `p`. -/
def inter (u : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => u
  | I :: t, p => if p % 2 = 1 then I &&& inter u t (p / 2) else inter u t (p / 2)

theorem testBit_hit : ∀ {t : List ℕ} {p j : ℕ}, (hit t p).testBit j = true →
    ∃ x I, t[x]? = some I ∧ p.testBit x = true ∧ I.testBit j = true
  | [], p, j, h => by
    rw [hit, Nat.zero_testBit] at h
    exact absurd h Bool.false_ne_true
  | I :: t, p, j, h => by
    rw [hit] at h
    have key : (hit t (p / 2)).testBit j = true → ∃ x J, (I :: t)[x]? = some J ∧ p.testBit x = true ∧ J.testBit j = true := by
      intro h1
      obtain ⟨x, J, h2, h3, h4⟩ := testBit_hit h1
      exact ⟨x + 1, J, h2, by rw [Nat.testBit_add_one]; exact h3, h4⟩
    by_cases hp : p % 2 = 1
    · rw [ite_eq_left hp, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h1 | h1
      · exact ⟨0, I, rfl, by rw [Nat.testBit_zero]; exact decide_eq_true hp, h1⟩
      · exact key h1
    · rw [ite_eq_right hp] at h
      exact key h

theorem testBit_inter {u : ℕ} : ∀ {t : List ℕ} {p j : ℕ}, (inter u t p).testBit j = true →
    ∀ x I, t[x]? = some I → p.testBit x = true → I.testBit j = true
  | [], _, _, _, _, _, hx, _ => by cases hx
  | I :: t, p, j, h, x, J, hx, hp => by
    rw [inter] at h
    have h1 : (inter u t (p / 2)).testBit j = true := by
      by_cases hp2 : p % 2 = 1
      · rw [ite_eq_left hp2, Nat.testBit_and, Bool.and_eq_true] at h
        exact h.2
      · rwa [ite_eq_right hp2] at h
    cases x with
    | zero =>
      have e : I = J := Option.some.inj hx
      rw [Nat.testBit_zero] at hp
      rw [ite_eq_left (of_decide_eq_true hp), Nat.testBit_and, Bool.and_eq_true] at h
      rw [← e]
      exact h.1
    | succ x =>
      rw [Nat.testBit_add_one] at hp
      exact testBit_inter h1 x J hx hp

/-! ### Star classes -/

/-- The entries that contain an exception. -/
def exBits (u : ℕ) (t E : List ℕ) : ℕ := E.foldr (fun p acc => inter u t p ||| acc) 0

/-- The class with centre `x` and exceptions `E`: the entries that contain `x` and meet all exceptions, and those that contain an
exception. -/
def classBits (u : ℕ) (t : List ℕ) (x : ℕ) (E : List ℕ) : ℕ :=
  E.foldr (fun p acc => hit t p &&& acc) (t.getD x 0) ||| exBits u t E

/-- Every entry of `ex` meets the exception `p`, or `p` is one end of the deleted edge and the entry contains the other end. If `p` is one
end, the check also asks that the other end is an exception of the same class. -/
def exOK (u : ℕ) (t : List ℕ) (Vm Wm ex p : ℕ) : Bool :=
  Nat.beq ((ex &&& hit t p) ||| cond (Nat.beq p Vm) (inter u t Wm) (cond (Nat.beq p Wm) (inter u t Vm) 0)) ex

/-- Any two exceptions meet or are the two ends of the deleted edge. -/
def classOK (u : ℕ) (t : List ℕ) (Vm Wm : ℕ) (E : List ℕ) : Bool := E.all (exOK u t Vm Wm (exBits u t E))

theorem testBit_foldr_and {f : ℕ → ℕ} {b j : ℕ} : ∀ {E : List ℕ}, (E.foldr (fun p acc => f p &&& acc) b).testBit j = true →
    b.testBit j = true ∧ ∀ p ∈ E, (f p).testBit j = true
  | [], h => ⟨h, fun _ hp => absurd hp List.not_mem_nil⟩
  | q :: E, h => by
    rw [List.foldr_cons, Nat.testBit_and, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := testBit_foldr_and h.2
    refine ⟨h1, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with h3 | h3
    · rw [h3]
      exact h.1
    · exact h2 p h3

theorem testBit_foldr_or {α : Type} {f : α → ℕ} {j : ℕ} : ∀ {E : List α}, (E.foldr (fun p acc => f p ||| acc) 0).testBit j = true →
    ∃ p ∈ E, (f p).testBit j = true
  | [], h => by
    rw [List.foldr_nil, Nat.zero_testBit] at h
    exact absurd h Bool.false_ne_true
  | q :: E, h => by
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h1
    · exact ⟨q, List.mem_cons_self, h1⟩
    · obtain ⟨p, hp, h2⟩ := testBit_foldr_or h1
      exact ⟨p, List.mem_cons_of_mem _ hp, h2⟩

theorem testBit_hit_vertex {VL : List ℕ} {j p : ℕ} {A : SGVert n k} (hj : VL[j]? = some (toMask A.1))
    (h : (hit (table n VL) p).testBit j = true) : ∃ y, y < n ∧ p.testBit y = true ∧ (toMask A.1).testBit y = true := by
  obtain ⟨y, I, h1, h2, h3⟩ := testBit_hit h
  obtain ⟨h4, h5⟩ := getElem?_table h1
  rw [h5, testBit_incid hj] at h3
  exact ⟨y, h4, h2, h3⟩

theorem testBit_inter_vertex {VL : List ℕ} {u j p : ℕ} {A : SGVert n k} (hj : VL[j]? = some (toMask A.1))
    (h : (inter u (table n VL) p).testBit j = true) : ∀ y, y < n → p.testBit y = true → (toMask A.1).testBit y = true := by
  intro y hy hp
  have h2 : (table n VL)[y]? = some (incid y VL) := by
    unfold table
    rw [List.getElem?_map, List.getElem?_range hy]
    rfl
  have h3 := testBit_inter h y _ h2 hp
  rwa [testBit_incid hj] at h3

/-- A vertex in a class contains the centre and meets all exceptions, or it contains an exception. -/
theorem class_cases {VL : List ℕ} {u x j : ℕ} {E : List ℕ} {A : SGVert n k} (hj : VL[j]? = some (toMask A.1))
    (h : (classBits u (table n VL) x E).testBit j = true) :
    ((toMask A.1).testBit x = true ∧ ∀ p ∈ E, ∃ y, y < n ∧ p.testBit y = true ∧ (toMask A.1).testBit y = true) ∨
      ((exBits u (table n VL) E).testBit j = true ∧
        ∃ p ∈ E, ∀ y, y < n → p.testBit y = true → (toMask A.1).testBit y = true) := by
  unfold classBits at h
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h
  · refine Or.inl ?_
    obtain ⟨h1, h2⟩ := testBit_foldr_and h
    refine ⟨?_, fun p hp => testBit_hit_vertex hj (h2 p hp)⟩
    cases hx : (table n VL)[x]? with
    | none =>
      rw [List.getD_eq_getElem?_getD, hx, Option.getD_none, Nat.zero_testBit] at h1
      exact absurd h1 Bool.false_ne_true
    | some I =>
      rw [List.getD_eq_getElem?_getD, hx, Option.getD_some, (getElem?_table hx).2, testBit_incid hj] at h1
      exact h1
  · obtain ⟨p, hp, h1⟩ := testBit_foldr_or h
    exact Or.inr ⟨h, p, hp, testBit_inter_vertex hj h1⟩

theorem not_disjoint_of_bit {A B : SGVert n k} {y : ℕ} (hA : (toMask A.1).testBit y = true) (hB : (toMask B.1).testBit y = true) :
    ¬ Disjoint A.1 B.1 := not_disjoint_of_testBit hA hB

/-- A vertex that contains another vertex is equal to it. -/
theorem eq_of_mask_le {A V : SGVert n k} (h : ∀ y, y < n → (toMask V.1).testBit y = true → (toMask A.1).testBit y = true) : A = V := by
  apply Subtype.ext
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    exact (testBit_toMask_fin A.1 i).mp (h i.val i.isLt ((testBit_toMask_fin V.1 i).mpr hi))
  · rw [A.2.1, V.2.1]

/-- Star classes that cover all vertices give a proper colouring of `SG(n,k) - VW`. -/
theorem colorable_of_classes {VL : List ℕ} (hVL : VertsComplete n k VL) (V W : SGVert n k) (cs : List (ℕ × List ℕ))
    (hcl : ∀ e ∈ cs, classOK (2 ^ VL.length - 1) (table n VL) (toMask V.1) (toMask W.1) e.2 = true)
    (hcov : cs.foldr (fun e acc => classBits (2 ^ VL.length - 1) (table n VL) e.1 e.2 ||| acc) 0 = 2 ^ VL.length - 1) :
    ((SG n k).deleteEdges {s(V, W)}).Colorable cs.length := by
  classical
  have hex : ∀ A : SGVert n k, ∃ c : Fin cs.length, ∃ j, VL[j]? = some (toMask A.1) ∧
      (classBits (2 ^ VL.length - 1) (table n VL) (cs.get c).1 (cs.get c).2).testBit j = true := by
    intro A
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (mem_of_vertsComplete hVL A)
    have hjl : j < VL.length := (List.getElem?_eq_some_iff.mp hj).1
    have h1 : (cs.foldr (fun e acc => classBits (2 ^ VL.length - 1) (table n VL) e.1 e.2 ||| acc) 0).testBit j = true := by
      rw [hcov, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hjl
    obtain ⟨e, he, h2⟩ := testBit_foldr_or (f := fun e : ℕ × List ℕ => classBits (2 ^ VL.length - 1) (table n VL) e.1 e.2) h1
    obtain ⟨c, hc⟩ := List.mem_iff_get.mp he
    exact ⟨c, j, hj, by rw [hc]; exact h2⟩
  choose col idx hidx hcol using hex
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  intro A B hAB heq
  rw [SimpleGraph.deleteEdges_adj] at hAB
  obtain ⟨⟨_, hdisj⟩, hnot⟩ := hAB
  have hA := class_cases (hidx A) (hcol A)
  have hB := class_cases (hidx B) (hcol B)
  rw [← heq] at hB
  have hE := hcl _ (List.get_mem cs (col A))
  generalize (cs.get (col A)).1 = x at hA hB
  generalize (cs.get (col A)).2 = E at hA hB hE
  unfold classOK at hE
  rw [List.all_eq_true] at hE
  rcases hA with ⟨hA1, hA2⟩ | ⟨-, p, hp, hA3⟩
  · rcases hB with ⟨hB1, -⟩ | ⟨-, q, hq, hB3⟩
    · exact not_disjoint_of_bit hA1 hB1 hdisj
    · obtain ⟨y, hy, h1, h2⟩ := hA2 q hq
      exact not_disjoint_of_bit h2 (hB3 y hy h1) hdisj
  · rcases hB with ⟨-, hB2⟩ | ⟨hBx, -⟩
    · obtain ⟨y, hy, h1, h2⟩ := hB2 p hp
      exact not_disjoint_of_bit (hA3 y hy h1) h2 hdisj
    · -- both contain an exception: the check for the exception `p` contained in `A`
      have h1 := Nat.eq_of_beq_eq_true (hE p hp)
      rw [← h1, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true] at hBx
      rcases hBx with ⟨-, h2⟩ | h2
      · obtain ⟨y, hy, h3, h4⟩ := testBit_hit_vertex (hidx B) h2
        exact not_disjoint_of_bit (hA3 y hy h3) h4 hdisj
      · apply hnot
        rw [Set.mem_singleton_iff]
        cases hpV : Nat.beq p (toMask V.1) with
        | true =>
          rw [hpV, Bool.cond_true] at h2
          rw [Nat.eq_of_beq_eq_true hpV] at hA3
          rw [eq_of_mask_le hA3, eq_of_mask_le (testBit_inter_vertex (hidx B) h2)]
        | false =>
          rw [hpV, Bool.cond_false] at h2
          cases hpW : Nat.beq p (toMask W.1) with
          | true =>
            rw [hpW, Bool.cond_true] at h2
            rw [Nat.eq_of_beq_eq_true hpW] at hA3
            rw [eq_of_mask_le hA3, eq_of_mask_le (testBit_inter_vertex (hidx B) h2), Sym2.eq_swap]
          | false =>
            rw [hpW, Bool.cond_false, Nat.zero_testBit] at h2
            exact absurd h2 Bool.false_ne_true

/-! ### Certificates -/

/-- A star certificate: a word, and for every colour the centre and the exceptions. -/
abbrev SCert : Type := List ℕ × List (ℕ × List ℕ)

/-- The check of one certificate for the level `(n, k)` and `m` colours; `t` is the table of the incidence numbers of the vertices of
`SG(n,k)`, and `u` has the binary digit `1` for every vertex. -/
def scertOK (t : List ℕ) (u n k m : ℕ) (c : SCert) : Bool :=
  Nat.beq (len c.1) n && Nat.beq c.1.sum (2 * k) && Nat.beq c.2.length m && c.2.all (fun e => classOK u t (evm n c.1) (odm n c.1) e.2) &&
    Nat.beq (c.2.foldr (fun e acc => classBits u t e.1 e.2 ||| acc) 0) u

theorem good_of_scert {VL t : List ℕ} {u n k m : ℕ} (hVL : VertsComplete n k VL) (ht : t = table n VL) (hu : u = 2 ^ VL.length - 1)
    {c : SCert} (h : scertOK t u n k m c = true) : Good m c.1 := by
  subst ht hu
  unfold scertOK at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have e1 := Nat.eq_of_beq_eq_true h1
  have e2 := Nat.eq_of_beq_eq_true h2
  have e3 := Nat.eq_of_beq_eq_true h3
  have e5 := Nat.eq_of_beq_eq_true h5
  rw [List.all_eq_true] at h4
  intro n' k' hn hk V W hadj hil hb
  obtain rfl : n' = n := hn.trans e1
  obtain rfl : k' = k := by omega
  rw [← e3]
  rcases masks_of_word hadj.2 hil hb with ⟨hV, hW⟩ | ⟨hV, hW⟩
  · exact colorable_of_classes hVL V W c.2 (fun e he => by rw [hV, hW]; exact h4 e he) e5
  · have h6 := colorable_of_classes hVL W V c.2 (fun e he => by rw [hV, hW]; exact h4 e he) e5
    rwa [Sym2.eq_swap] at h6

theorem good_of_scerts {VL t : List ℕ} {u n k m : ℕ} (hVL : VertsComplete n k VL) (ht : t = table n VL) (hu : u = 2 ^ VL.length - 1)
    {cs : List SCert} (h : cs.all (scertOK t u n k m) = true) : ∀ a ∈ cs.map Prod.fst, Good m a := by
  intro a ha
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
  exact good_of_scert hVL ht hu (List.all_eq_true.mp h c hc)

end SGCrit.Shape
