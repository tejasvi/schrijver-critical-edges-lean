import SGCrit.Structure
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Counting positions

`cnt P` is the number of positions `x : Fin n` with `P x`. The counting arguments of Section 4 of the note are
carried out with the elementary rules below: monotonicity, disjoint unions, splitting, and injections.
-/

namespace SGCrit

variable {n : ℕ}

open Classical in
/-- `ind p = 1` if `p` holds and `0` otherwise. -/
noncomputable def ind (p : Prop) : ℕ := if p then 1 else 0

theorem ind_of_pos {p : Prop} (h : p) : ind p = 1 := by
  simp [ind, h]

theorem ind_of_neg {p : Prop} (h : ¬p) : ind p = 0 := by
  simp [ind, h]

/-- The number of positions of `C_n` that satisfy `P`. -/
noncomputable def cnt (P : Fin n → Prop) : ℕ := ∑ x : Fin n, ind (P x)

theorem cnt_mono {P Q : Fin n → Prop} (h : ∀ x, P x → Q x) : cnt P ≤ cnt Q := by
  unfold cnt
  refine Finset.sum_le_sum (fun x _ => ?_)
  by_cases hp : P x
  · rw [ind_of_pos hp, ind_of_pos (h x hp)]
  · rw [ind_of_neg hp]
    exact Nat.zero_le _

theorem cnt_congr {P Q : Fin n → Prop} (h : ∀ x, P x ↔ Q x) : cnt P = cnt Q := by
  have : P = Q := funext (fun x => propext (h x))
  rw [this]

theorem cnt_or {P Q : Fin n → Prop} (h : ∀ x, P x → ¬ Q x) :
    cnt (fun x => P x ∨ Q x) = cnt P + cnt Q := by
  unfold cnt
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  show ind (P x ∨ Q x) = ind (P x) + ind (Q x)
  by_cases hp : P x
  · have e1 : ind (P x ∨ Q x) = 1 := ind_of_pos (Or.inl hp)
    have e2 : ind (P x) = 1 := ind_of_pos hp
    have e3 : ind (Q x) = 0 := ind_of_neg (h x hp)
    rw [e1, e2, e3]
  · by_cases hq : Q x
    · have e1 : ind (P x ∨ Q x) = 1 := ind_of_pos (Or.inr hq)
      have e2 : ind (P x) = 0 := ind_of_neg hp
      have e3 : ind (Q x) = 1 := ind_of_pos hq
      rw [e1, e2, e3]
    · have e1 : ind (P x ∨ Q x) = 0 := ind_of_neg (fun h' => h'.elim hp hq)
      have e2 : ind (P x) = 0 := ind_of_neg hp
      have e3 : ind (Q x) = 0 := ind_of_neg hq
      rw [e1, e2, e3]

theorem cnt_split (P q : Fin n → Prop) :
    cnt P = cnt (fun x => P x ∧ q x) + cnt (fun x => P x ∧ ¬ q x) := by
  have hd : ∀ x, (P x ∧ q x) → ¬ (P x ∧ ¬ q x) := fun x h h' => h'.2 h.2
  have h1 : cnt P = cnt (fun x => (P x ∧ q x) ∨ (P x ∧ ¬ q x)) :=
    cnt_congr (fun x => ⟨fun hp => (em (q x)).elim (fun hq => Or.inl ⟨hp, hq⟩)
      (fun hq => Or.inr ⟨hp, hq⟩), fun h => h.elim (fun h => h.1) (fun h => h.1)⟩)
  have h2 : cnt (fun x => (P x ∧ q x) ∨ (P x ∧ ¬ q x)) =
      cnt (fun x => P x ∧ q x) + cnt (fun x => P x ∧ ¬ q x) := cnt_or hd
  exact h1.trans h2

open Classical in
theorem cnt_eq_card (P : Fin n → Prop) : cnt P = (Finset.univ.filter P).card := by
  rw [Finset.card_filter]
  rfl

theorem cnt_mem (S : Finset (Fin n)) : cnt (· ∈ S) = S.card := by
  classical
  rw [cnt_eq_card]
  congr 1
  ext x
  simp

theorem cnt_eq_one (y : Fin n) : cnt (· = y) = 1 := by
  unfold cnt
  rw [Finset.sum_eq_single y]
  · exact ind_of_pos rfl
  · intro b _ hb
    exact ind_of_neg hb
  · intro h
    exact absurd (Finset.mem_univ y) h

theorem one_le_cnt {P : Fin n → Prop} {y : Fin n} (h : P y) : 1 ≤ cnt P := by
  rw [← cnt_eq_one y]
  exact cnt_mono (fun x hx => by rw [hx]; exact h)

theorem exists_of_one_le_cnt {P : Fin n → Prop} (h : 1 ≤ cnt P) : ∃ x, P x := by
  by_contra hne
  have h0 : cnt P = 0 := by
    unfold cnt
    exact Finset.sum_eq_zero (fun x _ => ind_of_neg (fun hx => hne ⟨x, hx⟩))
  omega

theorem cnt_le_one {P : Fin n → Prop} {y : Fin n} (h : ∀ x, P x → x = y) : cnt P ≤ 1 :=
  (cnt_mono h).trans (cnt_eq_one y).le

theorem cnt_le_of_inj {P Q : Fin n → Prop} (f : Fin n → Fin n) (hf : ∀ x, P x → Q (f x))
    (hinj : ∀ x y, P x → P y → f x = f y → x = y) : cnt P ≤ cnt Q := by
  classical
  rw [cnt_eq_card, cnt_eq_card]
  refine Finset.card_le_card_of_injOn f (fun x hx => ?_) (fun x hx y hy hxy => ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hf x hx
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact hinj x y hx hy hxy

end SGCrit
