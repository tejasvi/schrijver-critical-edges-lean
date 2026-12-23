import SGCrit.Spec
import Mathlib.Data.Nat.Bitwise

/-!
# Bitmasks of sets of positions of `C_n`

`toMask S` is the natural number whose binary digits are the indicator of `S ⊆ Fin n`. The finite checks of the
criticality thresholds run on such masks in the kernel; this module relates masks to sets: bit `i` of
`toMask S` is set iff `i ∈ S`, disjoint sets have masks with zero bitwise `and`, and `toMask` is injective.
-/

namespace SGCrit

variable {n : ℕ}

/-- `2 ^ i ||| acc`. -/
def orPow (i : Fin n) (acc : ℕ) : ℕ := 2 ^ (i : ℕ) ||| acc

instance : LeftCommutative (orPow (n := n)) :=
  ⟨fun a b c => by unfold orPow; rw [← Nat.lor_assoc, Nat.lor_comm (2 ^ (a : ℕ)), Nat.lor_assoc]⟩

/-- The bitmask of `S ⊆ Fin n`: the bitwise `or` of `2 ^ i` over `i ∈ S`. -/
def toMask (S : Finset (Fin n)) : ℕ := S.val.foldr orPow 0

theorem testBit_foldr_orPow (M : Multiset (Fin n)) (j : ℕ) :
    (M.foldr orPow 0).testBit j = true ↔ ∃ i ∈ M, (i : ℕ) = j := by
  induction M using Multiset.induction_on with
  | empty => simp [Nat.zero_testBit]
  | cons a M ih =>
    rw [Multiset.foldr_cons,
      show orPow a (Multiset.foldr orPow 0 M) = 2 ^ (a : ℕ) ||| Multiset.foldr orPow 0 M from rfl,
      Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, ih]
    simp only [Multiset.mem_cons]
    constructor
    · rintro (h | ⟨i, hi, rfl⟩)
      · exact ⟨a, Or.inl rfl, h⟩
      · exact ⟨i, Or.inr hi, rfl⟩
    · rintro ⟨i, (rfl | hi), rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨i, hi, rfl⟩

theorem testBit_toMask (S : Finset (Fin n)) (j : ℕ) :
    (toMask S).testBit j = true ↔ ∃ i ∈ S, (i : ℕ) = j := by
  unfold toMask
  rw [testBit_foldr_orPow]
  simp only [Finset.mem_val]

theorem testBit_toMask_fin (S : Finset (Fin n)) (i : Fin n) :
    (toMask S).testBit i = true ↔ i ∈ S := by
  rw [testBit_toMask]
  constructor
  · rintro ⟨i', hi', h⟩
    rwa [show i = i' from Fin.ext h.symm]
  · intro h
    exact ⟨i, h, rfl⟩

theorem toMask_land_eq_zero {A B : Finset (Fin n)} (h : Disjoint A B) :
    Nat.land (toMask A) (toMask B) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.zero_testBit]
  show (toMask A &&& toMask B).testBit j = false
  rw [Nat.testBit_and]
  cases hA : (toMask A).testBit j <;> cases hB : (toMask B).testBit j <;> simp only [Bool.and_false, Bool.and_true]
  obtain ⟨i, hi, rfl⟩ := (testBit_toMask A _).mp hA
  obtain ⟨i', hi', hii'⟩ := (testBit_toMask B _).mp hB
  rw [show i' = i from Fin.ext hii'] at hi'
  exact absurd hi' (Finset.disjoint_left.mp h hi)

theorem toMask_injective : Function.Injective (toMask : Finset (Fin n) → ℕ) := by
  intro A B h
  ext i
  rw [← testBit_toMask_fin A, ← testBit_toMask_fin B, h]

theorem not_disjoint_of_testBit {A B : Finset (Fin n)} {j : ℕ} (hA : (toMask A).testBit j = true)
    (hB : (toMask B).testBit j = true) : ¬ Disjoint A B := by
  intro h
  have h0 := toMask_land_eq_zero h
  have : (Nat.land (toMask A) (toMask B)).testBit j = true := by
    show (toMask A &&& toMask B).testBit j = true
    rw [Nat.testBit_and, hA, hB]; rfl
  rw [h0, Nat.zero_testBit] at this
  exact Bool.false_ne_true this

end SGCrit
