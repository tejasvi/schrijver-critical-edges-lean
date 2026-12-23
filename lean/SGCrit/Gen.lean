import SGCrit.Cert

/-!
# A generator of the vertices of `SG(n,k)`, as masks

`pathSets lo len k` lists the masks of the `k`-subsets of `{lo, …, lo + len - 1}` with no two consecutive
integers; `cycSets n k` lists the masks of the independent `k`-subsets of `C_n` (those avoiding `0`, then those
containing `0`). Both are defined by structural recursion, so the kernel evaluates them quickly, and
`vertsComplete_cycSets` shows that `cycSets n k` contains the mask of every vertex of `SG(n,k)` (`n ≥ 3`).
-/

namespace SGCrit

/-- `2 ^ i ||| acc` on natural-number positions. -/
def orPowN (i acc : ℕ) : ℕ := 2 ^ i ||| acc

instance : LeftCommutative orPowN :=
  ⟨fun a b c => by unfold orPowN; rw [← Nat.lor_assoc, Nat.lor_comm (2 ^ a), Nat.lor_assoc]⟩

/-- The bitmask of a finite set of natural numbers. -/
def natMask (T : Finset ℕ) : ℕ := T.val.foldr orPowN 0

theorem testBit_natMask (T : Finset ℕ) (j : ℕ) : (natMask T).testBit j = true ↔ j ∈ T := by
  unfold natMask
  suffices h : ∀ M : Multiset ℕ, (M.foldr orPowN 0).testBit j = true ↔ j ∈ M from
    (h T.val).trans (Iff.of_eq Finset.mem_val)
  intro M
  induction M using Multiset.induction_on with
  | empty => simp [Nat.zero_testBit]
  | cons a M ih =>
    rw [Multiset.foldr_cons,
      show orPowN a (Multiset.foldr orPowN 0 M) = 2 ^ a ||| Multiset.foldr orPowN 0 M from rfl,
      Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, ih, Multiset.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h

theorem natMask_empty : natMask ∅ = 0 := rfl

theorem natMask_insert {a : ℕ} {T : Finset ℕ} : natMask (insert a T) = natMask T ||| 2 ^ a := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Bool.eq_iff_iff, testBit_natMask, Nat.testBit_or, Bool.or_eq_true, testBit_natMask, Nat.testBit_two_pow,
    decide_eq_true_eq, Finset.mem_insert]
  constructor
  · rintro (h | h)
    · exact Or.inr h.symm
    · exact Or.inl h
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl h.symm

theorem toMask_eq_natMask {n : ℕ} (S : Finset (Fin n)) : toMask S = natMask (S.map Fin.valEmbedding) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Bool.eq_iff_iff, testBit_toMask, testBit_natMask, Finset.mem_map]
  simp [Fin.valEmbedding]

/-- The masks of the `k`-subsets of `{lo, …, lo + len - 1}` with no two consecutive integers. -/
def pathSets : ℕ → ℕ → ℕ → List ℕ
  | _, 0, k => if k = 0 then [0] else []
  | lo, 1, k => if k = 0 then [0] else if k = 1 then [2 ^ lo] else []
  | lo, len + 2, k => pathSets (lo + 1) (len + 1) k ++
      (match k with
       | 0 => []
       | k' + 1 => (pathSets (lo + 2) len k').map (fun m => m ||| 2 ^ lo))

/-- The masks of the independent `k`-subsets of `C_n`. -/
def cycSets (n k : ℕ) : List ℕ :=
  pathSets 1 (n - 1) k ++
    (match k with
     | 0 => []
     | k' + 1 => (pathSets 2 (n - 3) k').map (fun m => m ||| 1))

theorem mem_pathSets : ∀ (lo len k : ℕ) (T : Finset ℕ), (∀ i ∈ T, lo ≤ i ∧ i < lo + len) →
    (∀ i ∈ T, i + 1 ∉ T) → T.card = k → natMask T ∈ pathSets lo len k
  | lo, 0, k, T, hT, _, hk => by
    have hTe : T = ∅ := by
      rcases T.eq_empty_or_nonempty with h | ⟨i, hi⟩
      · exact h
      · exact absurd (hT i hi) (by omega)
    subst hTe
    rw [Finset.card_empty] at hk
    subst hk
    simp [pathSets, natMask_empty]
  | lo, 1, k, T, hT, _, hk => by
    have hsub : T ⊆ {lo} := fun i hi => by
      have := hT i hi; rw [Finset.mem_singleton]; omega
    rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl
    · rw [Finset.card_empty] at hk; subst hk; simp [pathSets, natMask_empty]
    · rw [Finset.card_singleton] at hk; subst hk
      simp only [pathSets, one_ne_zero, ↓reduceIte, List.mem_singleton]
      rw [show ({lo} : Finset ℕ) = insert lo ∅ from rfl, natMask_insert, natMask_empty, Nat.zero_or]
  | lo, len + 2, k, T, hT, hnc, hk => by
    simp only [pathSets, List.mem_append]
    by_cases hlo : lo ∈ T
    · right
      set T' := T.erase lo with hT'
      have hcard : T'.card + 1 = k := by
        rw [hT', Finset.card_erase_of_mem hlo]; have := Finset.card_pos.mpr ⟨lo, hlo⟩; omega
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨T'.card, hcard.symm⟩
      have hlo1 : lo + 1 ∉ T := hnc lo hlo
      have hT'b : ∀ i ∈ T', lo + 2 ≤ i ∧ i < lo + 2 + len := by
        intro i hi
        rw [hT', Finset.mem_erase] at hi
        have := hT i hi.2
        have hne1 : i ≠ lo + 1 := fun e => hlo1 (e ▸ hi.2)
        omega
      have hT'nc : ∀ i ∈ T', i + 1 ∉ T' := by
        intro i hi hi1
        rw [hT', Finset.mem_erase] at hi hi1
        exact hnc i hi.2 hi1.2
      have ih := mem_pathSets (lo + 2) len k' T' hT'b hT'nc (by omega)
      simp only [List.mem_map]
      refine ⟨natMask T', ih, ?_⟩
      rw [← natMask_insert, hT', Finset.insert_erase hlo]
    · left
      have hTb : ∀ i ∈ T, lo + 1 ≤ i ∧ i < lo + 1 + (len + 1) := by
        intro i hi
        have := hT i hi
        have hne : i ≠ lo := fun e => hlo (e ▸ hi)
        omega
      exact mem_pathSets (lo + 1) (len + 1) k T hTb hnc hk

theorem mem_cycSets {n k : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) (hS : CycIndep S) (hk : S.card = k) :
    toMask S ∈ cycSets n k := by
  rw [toMask_eq_natMask]
  set T := S.map Fin.valEmbedding with hTdef
  have hmemT : ∀ i, i ∈ T ↔ ∃ a ∈ S, a.val = i := fun i => by
    rw [hTdef, Finset.mem_map]; simp [Fin.valEmbedding]
  have hTlt : ∀ i ∈ T, i < n := fun i hi => by
    obtain ⟨a, -, rfl⟩ := (hmemT i).mp hi; exact a.isLt
  have hcard : T.card = k := by rw [hTdef, Finset.card_map, hk]
  have hT1 : ∀ i ∈ T, i + 1 < n → i + 1 ∉ T := by
    intro i hi hlt hi1
    obtain ⟨a, ha, rfl⟩ := (hmemT i).mp hi
    obtain ⟨b, hb, hb'⟩ := (hmemT _).mp hi1
    have : cycSucc a = b := Fin.ext (by
      show (a.val + 1) % n = b.val
      rw [Nat.mod_eq_of_lt hlt, hb'])
    exact hS a ha (this ▸ hb)
  have hT2 : n - 1 ∈ T → 0 ∉ T := by
    intro h1 h0
    obtain ⟨a, ha, ha'⟩ := (hmemT _).mp h1
    obtain ⟨b, hb, hb'⟩ := (hmemT _).mp h0
    have : cycSucc a = b := Fin.ext (by
      show (a.val + 1) % n = b.val
      rw [ha', show n - 1 + 1 = n by omega, Nat.mod_self, hb'])
    exact hS a ha (this ▸ hb)
  unfold cycSets
  rw [List.mem_append]
  by_cases h0 : 0 ∈ T
  · right
    set T' := T.erase 0 with hT'
    have hc : T'.card + 1 = k := by
      rw [hT', Finset.card_erase_of_mem h0, ← hcard]; have := Finset.card_pos.mpr ⟨0, h0⟩; omega
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨T'.card, hc.symm⟩
    have h1 : 1 ∉ T := hT1 0 h0 (by omega)
    have hn1 : n - 1 ∉ T := fun h => hT2 h h0
    have hT'b : ∀ i ∈ T', 2 ≤ i ∧ i < 2 + (n - 3) := by
      intro i hi
      rw [hT', Finset.mem_erase] at hi
      have := hTlt i hi.2
      have hi1 : i ≠ 1 := fun e => h1 (e ▸ hi.2)
      have hin : i ≠ n - 1 := fun e => hn1 (e ▸ hi.2)
      omega
    have hT'nc : ∀ i ∈ T', i + 1 ∉ T' := by
      intro i hi hi1
      rw [hT', Finset.mem_erase] at hi hi1
      exact hT1 i hi.2 (by have := hTlt _ hi1.2; omega) hi1.2
    have ih := mem_pathSets 2 (n - 3) k' T' hT'b hT'nc (by omega)
    simp only [List.mem_map]
    refine ⟨natMask T', ih, ?_⟩
    rw [show (1 : ℕ) = 2 ^ 0 from rfl, ← natMask_insert, hT', Finset.insert_erase h0]
  · left
    have hTb : ∀ i ∈ T, 1 ≤ i ∧ i < 1 + (n - 1) := by
      intro i hi
      have := hTlt i hi
      have hne : i ≠ 0 := fun e => h0 (e ▸ hi)
      omega
    have hnc : ∀ i ∈ T, i + 1 ∉ T := by
      intro i hi hi1
      by_cases hlt : i + 1 < n
      · exact hT1 i hi hlt hi1
      · exact absurd (hTlt _ hi1) hlt
    exact mem_pathSets 1 (n - 1) k T hTb hnc hcard

theorem vertsComplete_cycSets {n k : ℕ} (hn : 3 ≤ n) : VertsComplete n k (cycSets n k) :=
  fun S hS hind => mem_cycSets hn S hind (Finset.mem_powersetCard.mp hS).2

end SGCrit
