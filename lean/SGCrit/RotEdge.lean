import SGCrit.Basic
import SGCrit.Cover

/-!
# Rotating an edge of `SG(n,k)`

Rotations of `C_n` act on `SG(n,k)` (`rotV`, module `SGCrit.Arc`, which also shows that they preserve interlacing
and colourability of `SG(n,k) - VW`). Here: they preserve the property of having three cyclically consecutive
positions in `V ∪ W`, and every edge can be rotated so that `0 ∈ V`.
-/

namespace SGCrit

variable {n k : ℕ}

/-- Three cyclically consecutive positions in `A ∪ B`. -/
def HasThree (A B : Finset (Fin n)) : Prop :=
  ∃ x : Fin n, (x ∈ A ∨ x ∈ B) ∧ (cycSucc x ∈ A ∨ cycSucc x ∈ B) ∧
    (cycSucc (cycSucc x) ∈ A ∨ cycSucc (cycSucc x) ∈ B)

theorem hasThree_of_rotSet (r : ℕ) {A B : Finset (Fin n)} (h : HasThree (rotSet r A) (rotSet r B)) :
    HasThree A B := by
  obtain ⟨x, h0, h1, h2⟩ := h
  obtain ⟨y, rfl⟩ := rot_surjective r x
  refine ⟨y, ?_, ?_, ?_⟩
  · simpa only [rot_mem_rotSet] using h0
  · rw [← rot_cycSucc] at h1; simpa only [rot_mem_rotSet] using h1
  · rw [← rot_cycSucc, ← rot_cycSucc] at h2; simpa only [rot_mem_rotSet] using h2

/-- Every vertex `V` with `k ≥ 1` has a rotation containing `0`. -/
theorem exists_rot_zero (V : SGVert n k) (hk : 1 ≤ k) (hn : 0 < n) :
    ∃ r, (⟨0, hn⟩ : Fin n) ∈ (rotV r V).1 := by
  have hne : V.1.Nonempty := by
    rw [← Finset.card_pos, V.2.1]; omega
  obtain ⟨v, hv⟩ := hne
  refine ⟨n - v.val, ?_⟩
  show (⟨0, hn⟩ : Fin n) ∈ rotSet (n - v.val) V.1
  rw [mem_rotSet]
  refine ⟨v, hv, Fin.ext ?_⟩
  show (v.val + (n - v.val)) % n = 0
  rw [show v.val + (n - v.val) = n by have := v.isLt; omega, Nat.mod_self]

end SGCrit
