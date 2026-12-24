import SGCrit.QGXG.ConvRec

/-!
# Section 9: the edge labels defined by the recursion

`lab n k = (EK(n,k), EB(n,k))` is defined by the recursion of Lemma 9.8 of the note, with equality in all its parts (`E_3`
without the non-singularity condition, which makes no difference: by `SGCrit.QGXG.xg_sub_qg` and
`SGCrit.QGXG.qg_sub_xg` the pairs of `EK(n,k)`, for `k ≥ 1` and `n ≥ 2k+1`, are the almost-interlacing ones in either case).
That these are the label sets of the complexes of [KS17] is what the named input `KSRecEq` says, and is not proved. The
values for `n ≤ 2k` and `EB(2k+1,k)` have no meaning and are not used. The families satisfy `KSRec` and `KSRecInv`
(`labK_rec`, `labK_recInv`). So the recursion has a solution, and the equality of Theorem 1.5 holds for the graph defined by
it with no named input.
-/

namespace SGCrit.QGXG

/-- `EB(n,k)` from `K = EK(n - 1, k)` and `B' = EB(n - 2, k - 1)` (Lemma 9.8 (1) for `k = 1`, (2) for `k ≥ 2`). -/
def stepEB (n k : ℕ) (K B' : Set (Finset ℕ × Finset ℕ)) : Set (Finset ℕ × Finset ℕ) :=
  {p | (k = 1 ∧ (p ∈ K ∨ ∃ b, 1 ≤ b ∧ b ≤ n - 1 ∧ p = ({n}, {b}))) ∨
    (k ≠ 1 ∧ (p ∈ K ∨ (∃ C B, (C, B) ∈ K ∧ p = (cl C n, B)) ∨
      (∃ C Z, (C, Z) ∈ K ∧ IsV (n - 2) k Z ∧ p = (cl C n, cl Z (n - 1))) ∨
      (∃ P Q, (P, Q) ∈ B' ∧ p = (g n Q, g' n (k - 1) P))))}

/-- `EK(n,k)` from `E = EB(n,k)` (Lemma 9.8 (1) for `n = 2k + 1`, (3) otherwise). -/
def stepEK (n k : ℕ) (E : Set (Finset ℕ × Finset ℕ)) : Set (Finset ℕ × Finset ℕ) :=
  {p | (n = 2 * k + 1 ∧ ∃ j, 1 ≤ j ∧ j ≤ 2 * k + 1 ∧ (p = (I k j, I k (j + 1)) ∨ p = (I k (j + 1), I k j))) ∨
    (n ≠ 2 * k + 1 ∧ (p ∈ E ∨ (p.2, p.1) ∈ E))}

/-- `lab n k = (EK(n,k), EB(n,k))`, defined by recursion on `n`. -/
def lab : ℕ → ℕ → Set (Finset ℕ × Finset ℕ) × Set (Finset ℕ × Finset ℕ)
  | 0, _ => (∅, ∅)
  | 1, _ => (∅, ∅)
  | n + 2, k => (stepEK (n + 2) k (stepEB (n + 2) k (lab (n + 1) k).1 (lab n (k - 1)).2),
      stepEB (n + 2) k (lab (n + 1) k).1 (lab n (k - 1)).2)

/-- The family `EK(n,k)` defined by the recursion. -/
def labK (n k : ℕ) : Set (Finset ℕ × Finset ℕ) := (lab n k).1

/-- The family `EB(n,k)` defined by the recursion. -/
def labB (n k : ℕ) : Set (Finset ℕ × Finset ℕ) := (lab n k).2

theorem labB_eq {n k : ℕ} (hn : 2 ≤ n) : labB n k = stepEB n k (labK (n - 1) k) (labB (n - 2) (k - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rfl

theorem labK_eq {n k : ℕ} (hn : 2 ≤ n) : labK n k = stepEK n k (labB n k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rfl

/-- The families defined by the recursion satisfy `KSRec`. -/
theorem labK_rec : KSRec labK labB where
  base k hk p hp := by
    rw [labK_eq (by omega)] at hp
    rcases hp with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd rfl h
  one n hn p hp := by
    rw [labB_eq (by omega)] at hp
    rcases hp with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd rfl h
  step n k hk hn p hp := by
    rw [labB_eq (by omega)] at hp
    rcases hp with ⟨h, -⟩ | ⟨-, h⟩
    · omega
    · exact h
  swap n k hk hn p hp := by
    rw [labK_eq (by omega)] at hp
    rcases hp with ⟨h, -⟩ | ⟨-, h⟩
    · omega
    · exact h

/-- The families defined by the recursion satisfy `KSRecInv`. -/
theorem labK_recInv : KSRecInv labK labB where
  base k hk j hj1 hj2 := by
    rw [labK_eq (by omega)]
    exact ⟨Or.inl ⟨rfl, j, hj1, hj2, Or.inl rfl⟩, Or.inl ⟨rfl, j, hj1, hj2, Or.inr rfl⟩⟩
  one_old n hn p hp := by
    rw [labB_eq (by omega)]
    exact Or.inl ⟨rfl, Or.inl hp⟩
  one_new n hn b hb1 hb2 := by
    rw [labB_eq (by omega)]
    exact Or.inl ⟨rfl, Or.inr ⟨b, hb1, hb2, rfl⟩⟩
  old n k hk hn p hp := by
    rw [labB_eq (by omega)]
    exact Or.inr ⟨by omega, Or.inl hp⟩
  clone n k hk hn C B h := by
    rw [labB_eq (by omega)]
    exact Or.inr ⟨by omega, Or.inr (Or.inl ⟨C, B, h, rfl⟩)⟩
  fill n k hk hn P Q h := by
    rw [labB_eq (by omega)]
    exact Or.inr ⟨by omega, Or.inr (Or.inr (Or.inr ⟨P, Q, h, rfl⟩))⟩
  swap n k hk hn A B h := by
    rw [labK_eq (by omega)]
    exact ⟨Or.inr ⟨by omega, Or.inl h⟩, Or.inr ⟨by omega, Or.inr h⟩⟩

end SGCrit.QGXG
