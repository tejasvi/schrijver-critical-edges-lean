import SGCrit.GaleSign
import SGCrit.GaleComb
import Mathlib.Order.Interval.Finset.Fin

/-!
# Gale's lemma ([ST20, Lemma 18])

The points are `x_i = (-1)^i γ(i) / ‖γ(i)‖` (`i = 0, …, d + 2k - 1`) for the moment curve
`γ(t) = (1, t, …, t^d)`, as in the proof attributed to Ziegler (Matoušek, *Using the Borsuk–Ulam theorem*,
Lemma 3.5.1). For `x ≠ 0`, `⟪x, γ(t)⟫ = p(t)` is a nonzero polynomial of degree at most `d`, and
`⟪x, x_i⟫` has the sign of `(-1)^i p(i)`. With `N(t)` the number of roots above `t` and `Z(<i)` the number of
positions below `i` where `p` vanishes, the potential `h(i) = N(i) + Z(<i)` never increases along the positions
where `p` does not vanish, drops at every break (`sign_formula`), and lies between the number `z` of vanishing
positions and the number `R ≤ d` of roots. So there are at most `R - z` breaks, at least `2k` positions remain
that alternate in sign, and `extract` gives the interlacing edge.
-/

open Polynomial

namespace SGCrit

/-- The polynomial `p_a(t) = ∑_j a_j t^j` of a vector `a ∈ ℝ^{d+1}`. -/
noncomputable def polyOf {d : ℕ} (a : Euc d) : ℝ[X] := ∑ j : Fin (d + 1), C (a j) * X ^ (j : ℕ)

theorem polyOf_eval {d : ℕ} (a : Euc d) (t : ℝ) :
    (polyOf a).eval t = ∑ j : Fin (d + 1), a j * t ^ (j : ℕ) := by
  simp [polyOf, eval_finsetSum]

theorem polyOf_coeff {d : ℕ} (a : Euc d) (j : Fin (d + 1)) : (polyOf a).coeff (j : ℕ) = a j := by
  rw [polyOf, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    exact ite_eq_right (fun h => hb (Fin.ext h.symm))
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem polyOf_ne_zero {d : ℕ} (a : Euc d) (ha : a ≠ 0) : polyOf a ≠ 0 := by
  intro h
  apply ha
  ext j
  have h1 := polyOf_coeff a j
  rw [h, coeff_zero] at h1
  rw [← h1]
  rfl

theorem polyOf_natDegree {d : ℕ} (a : Euc d) : (polyOf a).natDegree ≤ d := by
  unfold polyOf
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 j.isLt)

/-- The point `γ(t) = (1, t, …, t^d)` of the moment curve. -/
noncomputable def gam (d : ℕ) (t : ℝ) : Euc d := WithLp.toLp 2 (fun j : Fin (d + 1) => t ^ (j : ℕ))

theorem inner_gam {d : ℕ} (a : Euc d) (t : ℝ) : inner ℝ a (gam d t) = (polyOf a).eval t := by
  rw [polyOf_eval, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp only [gam, PiLp.toLp_apply, RCLike.inner_apply, conj_trivial]
  ring

theorem gam_ne_zero (d : ℕ) (t : ℝ) : gam d t ≠ 0 := by
  intro h
  have h1 : (gam d t) 0 = 1 := by simp [gam]
  rw [h] at h1
  simp at h1

/-- The points of Gale's lemma: `x_i = (-1)^i γ(i) / ‖γ(i)‖`. -/
noncomputable def galePt (d i : ℕ) : Euc d := ((-1 : ℝ) ^ i / ‖gam d i‖) • gam d i

theorem norm_galePt (d i : ℕ) : ‖galePt d i‖ = 1 := by
  have h := norm_pos_iff.2 (gam_ne_zero d i)
  rw [galePt, norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos h]
  field_simp

theorem inner_galePt {d : ℕ} (a : Euc d) (i : ℕ) :
    inner ℝ a (galePt d i) = ((-1 : ℝ) ^ i * (polyOf a).eval (i : ℝ)) / ‖gam d i‖ := by
  rw [galePt, inner_smul_right, inner_gam]
  ring

/-- Gale's lemma for the points `galePt`: for `x ≠ 0` some interlacing edge `VW` of `SG(d+2k, k)` has
`⟪x, x_i⟫ > 0` on `V` and `⟪x, x_j⟫ < 0` on `W`. -/
theorem gale (d k : ℕ) (hk : 1 ≤ k) (x : Euc d) (hx : x ≠ 0) :
    ∃ V W : SGVert (d + 2 * k) k, (SG (d + 2 * k) k).Adj V W ∧ Interlacing V.1 W.1 ∧
      (∀ i ∈ V.1, 0 < inner ℝ x (galePt d i.val)) ∧ (∀ j ∈ W.1, inner ℝ x (galePt d j.val) < 0) := by
  classical
  have hp : polyOf x ≠ 0 := polyOf_ne_zero x hx
  have hdeg : (polyOf x).natDegree ≤ d := polyOf_natDegree x
  obtain ⟨c, hc, hsign⟩ := sign_formula (polyOf x) hp
  set p := polyOf x with hp_def
  set n := d + 2 * k with hn
  let zero : Fin n → Prop := fun i => p.eval (i.val : ℝ) = 0
  let pos : Fin n → Prop := fun i => 0 < (-1 : ℝ) ^ i.val * p.eval (i.val : ℝ)
  -- the sign of a position in terms of the parity of `N(i) + i`
  have hpos : ∀ i : Fin n, ¬ zero i → (pos i ↔ (0 < c ↔ (nAbove p (i.val : ℝ) + i.val) % 2 = 0)) := by
    intro i hi
    have hs := hsign (i.val : ℝ) hi
    have hsq : ((-1 : ℝ) ^ i.val) * ((-1 : ℝ) ^ i.val) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    have hq : c * p.eval (i.val : ℝ) * (-1 : ℝ) ^ nAbove p (i.val : ℝ) =
        c * ((-1 : ℝ) ^ i.val * p.eval (i.val : ℝ)) * (-1 : ℝ) ^ (nAbove p (i.val : ℝ) + i.val) := by
      rw [pow_add]
      calc c * p.eval (i.val : ℝ) * (-1 : ℝ) ^ nAbove p (i.val : ℝ)
          = c * p.eval (i.val : ℝ) * (-1 : ℝ) ^ nAbove p (i.val : ℝ) *
              (((-1 : ℝ) ^ i.val) * ((-1 : ℝ) ^ i.val)) := by rw [hsq, mul_one]
        _ = c * ((-1 : ℝ) ^ i.val * p.eval (i.val : ℝ)) *
              ((-1 : ℝ) ^ nAbove p (i.val : ℝ) * (-1 : ℝ) ^ i.val) := by ring
    rw [hq] at hs
    show 0 < (-1 : ℝ) ^ i.val * p.eval (i.val : ℝ) ↔ _
    rcases Nat.even_or_odd (nAbove p (i.val : ℝ) + i.val) with he | ho
    · rw [he.neg_one_pow, mul_one] at hs
      have hE : (nAbove p (i.val : ℝ) + i.val) % 2 = 0 := Nat.even_iff.1 he
      rw [iff_true_intro hE, iff_true]
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨fun _ => h1, fun _ => h2⟩
      · exact ⟨fun h => absurd h (not_lt.2 h2.le), fun h => absurd h (not_lt.2 h1.le)⟩
    · rw [ho.neg_one_pow, mul_neg_one] at hs
      have hE : ¬ (nAbove p (i.val : ℝ) + i.val) % 2 = 0 := by
        have := Nat.odd_iff.1 ho
        omega
      rw [iff_false_intro hE, iff_false]
      have hneg : c * ((-1 : ℝ) ^ i.val * p.eval (i.val : ℝ)) < 0 := neg_pos.1 hs
      rcases mul_neg_iff.1 hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨fun h => absurd h (not_lt.2 h2.le), fun h => absurd h1 h⟩
      · exact ⟨fun _ => not_lt.2 h1.le, fun _ => h2⟩
  -- counting vanishing positions and roots
  let Zlt : Fin n → ℕ := fun i => (Finset.univ.filter (fun l : Fin n => l < i ∧ zero l)).card
  let Zgt : Fin n → ℕ := fun i => (Finset.univ.filter (fun l : Fin n => i < l ∧ zero l)).card
  let Zb : Fin n → Fin n → ℕ := fun i j => (Finset.univ.filter (fun l : Fin n => i < l ∧ l < j ∧ zero l)).card
  let hpot : Fin n → ℕ := fun i => nAbove p (i.val : ℝ) + Zlt i
  set R := Multiset.card p.roots with hR
  set z := (Finset.univ.filter zero).card with hz
  have hcast : ∀ a b : Fin n, a < b → (a.val : ℝ) < (b.val : ℝ) := fun a b hab => by
    exact_mod_cast Fin.lt_def.1 hab
  have hnotroot : ∀ j : Fin n, ¬ zero j → (j.val : ℝ) ∉ p.roots := fun j hj h => hj ((mem_roots hp).1 h)
  -- a set of vanishing positions has at most as many elements as the roots in the corresponding range
  have hle_roots : ∀ (P : ℝ → Prop) [DecidablePred P] (S : Finset (Fin n)), (∀ l ∈ S, zero l ∧ P (l.val : ℝ)) →
      S.card ≤ Multiset.card (p.roots.filter P) := by
    intro P _ S hS
    have hinj : Function.Injective (fun l : Fin n => (l.val : ℝ)) := fun a b hab =>
      Fin.ext (by
        have h : ((a.val : ℕ) : ℝ) = ((b.val : ℕ) : ℝ) := hab
        exact_mod_cast h)
    rw [← Finset.card_image_of_injective S hinj]
    apply card_le_roots_filter p hp P
    intro t ht
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 ht
    exact hS l hl
  -- splitting the vanishing positions below `j` at a position `i < j` where `p` does not vanish
  have hZsplit : ∀ i j : Fin n, ¬ zero i → i < j → Zlt j = Zlt i + Zb i j := by
    intro i j hi hij
    have heq : Finset.univ.filter (fun l : Fin n => l < j ∧ zero l) =
        Finset.univ.filter (fun l : Fin n => l < i ∧ zero l) ∪
          Finset.univ.filter (fun l : Fin n => i < l ∧ l < j ∧ zero l) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨hlj, hl⟩
        rcases lt_trichotomy l i with h | h | h
        · exact Or.inl ⟨h, hl⟩
        · exact absurd (h ▸ hl) hi
        · exact Or.inr ⟨h, hlj, hl⟩
      · rintro (⟨h, hl⟩ | ⟨_, h, hl⟩)
        · exact ⟨h.trans hij, hl⟩
        · exact ⟨h, hl⟩
    have hdisj : Disjoint (Finset.univ.filter (fun l : Fin n => l < i ∧ zero l))
        (Finset.univ.filter (fun l : Fin n => i < l ∧ l < j ∧ zero l)) := by
      rw [Finset.disjoint_filter]
      intro l _ h1 h2
      exact absurd h1.1 (not_lt.2 h2.1.le)
    show (Finset.univ.filter (fun l : Fin n => l < j ∧ zero l)).card = _
    rw [heq, Finset.card_union_of_disjoint hdisj]
  -- the potential never increases and drops at every break
  have hstep : ∀ i j : Fin n, ¬ zero i → ¬ zero j → i < j →
      nAbove p (i.val : ℝ) = Multiset.card (p.roots.filter (fun r => (i.val : ℝ) < r ∧ r < (j.val : ℝ))) +
        nAbove p (j.val : ℝ) ∧
      Zb i j ≤ Multiset.card (p.roots.filter (fun r => (i.val : ℝ) < r ∧ r < (j.val : ℝ))) := by
    intro i j hi hj hij
    constructor
    · exact card_filter_split p.roots _ _ (hcast i j hij) (hnotroot j hj)
    · apply hle_roots
      intro l hl
      have hl' := (Finset.mem_filter.1 hl).2
      exact ⟨hl'.2.2, hcast i l hl'.1, hcast l j hl'.2.1⟩
  have hmono : ∀ i j : Fin n, ¬ zero i → ¬ zero j → i < j → hpot j ≤ hpot i := by
    intro i j hi hj hij
    obtain ⟨h1, h2⟩ := hstep i j hi hj hij
    have h3 := hZsplit i j hi hij
    show nAbove p (j.val : ℝ) + Zlt j ≤ nAbove p (i.val : ℝ) + Zlt i
    omega
  have hdrop : ∀ i j : Fin n, ¬ zero i → ¬ zero j → i < j → (∀ l : Fin n, i < l → l < j → zero l) →
      (pos i ↔ pos j) → hpot j + 1 ≤ hpot i := by
    intro i j hi hj hij hbt hs
    obtain ⟨h1, h2⟩ := hstep i j hi hj hij
    have h3 := hZsplit i j hi hij
    have hZb : Zb i j = j.val - i.val - 1 := by
      show (Finset.univ.filter (fun l : Fin n => i < l ∧ l < j ∧ zero l)).card = _
      have heq : Finset.univ.filter (fun l : Fin n => i < l ∧ l < j ∧ zero l) = Finset.Ioo i j := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioo]
        exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hbt l h.1 h.2⟩⟩
      rw [heq, Fin.card_Ioo]
    have hij' := Fin.lt_def.1 hij
    have hpar : (nAbove p (i.val : ℝ) + i.val) % 2 = 0 ↔ (nAbove p (j.val : ℝ) + j.val) % 2 = 0 := by
      have e1 := hpos i hi
      have e2 := hpos j hj
      tauto
    show nAbove p (j.val : ℝ) + Zlt j + 1 ≤ nAbove p (i.val : ℝ) + Zlt i
    by_contra hcon
    rcases Nat.mod_two_eq_zero_or_one (nAbove p (i.val : ℝ) + i.val) with h0 | h0
    · have := hpar.1 h0
      omega
    · have h4 : ¬ (nAbove p (j.val : ℝ) + j.val) % 2 = 0 := fun h => by
        have := hpar.2 h
        omega
      omega
  have hbd : ∀ j : Fin n, ¬ zero j → z ≤ hpot j ∧ hpot j ≤ R := by
    intro j hj
    have hsplit := card_split_at p.roots (j.val : ℝ) (hnotroot j hj)
    have hlt : Zlt j ≤ Multiset.card (p.roots.filter (fun r => r < (j.val : ℝ))) := by
      apply hle_roots
      intro l hl
      have hl' := (Finset.mem_filter.1 hl).2
      exact ⟨hl'.2, hcast l j hl'.1⟩
    have hgt : Zgt j ≤ nAbove p (j.val : ℝ) := by
      apply hle_roots
      intro l hl
      have hl' := (Finset.mem_filter.1 hl).2
      exact ⟨hl'.2, hcast j l hl'.1⟩
    have hzsplit : z = Zlt j + Zgt j := by
      have heq : Finset.univ.filter zero = Finset.univ.filter (fun l : Fin n => l < j ∧ zero l) ∪
          Finset.univ.filter (fun l : Fin n => j < l ∧ zero l) := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · intro hl
          rcases lt_trichotomy l j with h | h | h
          · exact Or.inl ⟨h, hl⟩
          · exact absurd (h ▸ hl) hj
          · exact Or.inr ⟨h, hl⟩
        · rintro (⟨_, hl⟩ | ⟨_, hl⟩) <;> exact hl
      have hdisj : Disjoint (Finset.univ.filter (fun l : Fin n => l < j ∧ zero l))
          (Finset.univ.filter (fun l : Fin n => j < l ∧ zero l)) := by
        rw [Finset.disjoint_filter]
        intro l _ h1 h2
        exact absurd h1.1 (not_lt.2 h2.1.le)
      rw [hz, heq, Finset.card_union_of_disjoint hdisj]
    unfold nAbove at hgt hsplit
    show z ≤ nAbove p (j.val : ℝ) + Zlt j ∧ nAbove p (j.val : ℝ) + Zlt j ≤ R
    unfold nAbove
    omega
  have hzR : z ≤ R := by
    have h1 := hle_roots (fun _ => True) (Finset.univ.filter zero)
      (fun l hl => ⟨(Finset.mem_filter.1 hl).2, trivial⟩)
    rw [Multiset.filter_true] at h1
    exact h1
  have hRd : R ≤ d := (card_roots' p).trans hdeg
  -- the breaks and the alternating positions
  have hbreaks := card_breaks_le (zero := zero) (pos := pos) hpot z R hmono hdrop hbd
  let G := Finset.univ.filter (fun i : Fin n => ¬ zero i ∧ ¬ IsBreak zero pos i)
  have hGcard : 2 * k ≤ G.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (fun i : Fin n => ¬ zero i))
      (IsBreak zero pos)
    have h2 : (Finset.univ.filter (fun i : Fin n => ¬ zero i)).filter (IsBreak zero pos) =
        Finset.univ.filter (IsBreak zero pos) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
    have h3 : (Finset.univ.filter (fun i : Fin n => ¬ zero i)).filter (fun i => ¬ IsBreak zero pos i) = G := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, G]
    have h4 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) zero
    rw [Finset.card_univ, Fintype.card_fin] at h4
    rw [h2, h3] at h1
    omega
  have halt : ∀ g ∈ G, ∀ g' ∈ G, g < g' → (∀ l ∈ G, ¬ (g < l ∧ l < g')) → ¬ (pos g ↔ pos g') := by
    intro g hg g' hg' hlt hbt
    have hg1 := (Finset.mem_filter.1 hg).2
    have hg1' := (Finset.mem_filter.1 hg').2
    apply alt_of_not_break g g' hg1.1 hg1'.1 hg1'.2 hlt
    intro l hgl hlg hl0
    by_contra hb
    exact hbt l (Finset.mem_filter.2 ⟨Finset.mem_univ _, hl0, hb⟩) ⟨hgl, hlg⟩
  obtain ⟨V, W, hadj, hint, hV, hW⟩ := extract hk pos G hGcard halt
  refine ⟨V, W, hadj, hint, ?_, ?_⟩
  · intro i hi
    obtain ⟨-, hpi⟩ := hV i hi
    rw [inner_galePt]
    exact div_pos hpi (norm_pos_iff.2 (gam_ne_zero d _))
  · intro j hj
    obtain ⟨hjG, hpj⟩ := hW j hj
    have hj0 : ¬ zero j := (Finset.mem_filter.1 hjG).2.1
    rw [inner_galePt]
    apply div_neg_of_neg_of_pos _ (norm_pos_iff.2 (gam_ne_zero d _))
    have hne : (-1 : ℝ) ^ j.val * p.eval (j.val : ℝ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) hj0
    exact lt_of_le_of_ne (not_lt.1 hpj) hne

/-- [ST20, Lemma 18] (`stmt_gale`), with the points `galePt`. -/
theorem gale_stmt : stmt_gale := by
  intro d k hk
  refine ⟨fun i => ⟨galePt d i.val, mem_sphere_zero_iff_norm.2 (norm_galePt d i.val)⟩, fun x => ?_⟩
  have hx : (x : Euc d) ≠ 0 := by
    intro h
    have := mem_sphere_zero_iff_norm.1 x.2
    rw [h, norm_zero] at this
    exact zero_ne_one this
  obtain ⟨V, W, hadj, hint, hV, hW⟩ := gale d k hk x hx
  refine ⟨V, W, hadj, hint, fun i hi => hV i hi, fun j hj => ?_⟩
  rw [inner_neg_left]
  exact neg_pos.2 (hW j hj)

end SGCrit
