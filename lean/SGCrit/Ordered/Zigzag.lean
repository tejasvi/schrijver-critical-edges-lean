import SGCrit.Ordered.Bound
import SGCrit.Ordered.Fan

/-!
# Vertices of many colours (Proposition 10.7 and Corollary 10.8 (1) of version 7 of the note)

Let `t = n - 2k + 2`, and let `c` be a proper colouring of `LG(n,k)` with natural numbers. Fan's lemma, applied to the labels of
`SGCrit.Ordered.Bound`, gives `n` pairwise comparable sign vectors `Z 0, …, Z (n - 1)` whose numbers increase and whose first signs are
`+, -, +, …`. The number of `Z i` is at least `i`, so the last `t` of them have at least `2k - 1` blocks, and their numbers are
`2k - 2 + c(v(Z i))`. Let `w i = v(Z (2k - 2 + i))` for `i < t`. The colours of `w 0, …, w (t - 1)` increase. If `i - j` is odd, the
vectors have different first signs, so `w i` and `w j` are adjacent vertices of `LG(n,k)` (`isV_vs`, `arrow_vs`). This is Proposition
10.7 (`lg_zigzag`).

The neighbours `w 0, w 2, w 4, …` of `w 1` have `⌈t/2⌉` different colours, all different from the colour of `w 1`. This is Corollary
10.8 (1), the bound for the local chromatic number (`lg_local`). It is deduced from Proposition 10.7 as in the paper of G. Simonyi and
G. Tardos (Combinatorica 26 (2006) 587–626).
-/

namespace SGCrit.Ordered

open SGCrit.QGXG (IsV Vtx)

/-- **Proposition 10.7 of the note.** -/
theorem lg_zigzag : stmt_lg_zigzag := by
  intro n k hk hn c hc
  classical
  obtain ⟨c', hc'⟩ : ∃ c' : Finset ℕ → ℕ, ∀ A, c' A = if h : IsV n k A then c ⟨A, h⟩ else 0 := ⟨_, fun _ => rfl⟩
  have hcv : ∀ A : Vtx n k, c' A.1 = c A := fun A => by rw [hc', dite_eq_left A.2]
  have hcp : ∀ A B, IsV n k A → IsV n k B → Arrow A B → c' A ≠ c' B := by
    intro A B hA hB hAB he
    have h1 := hcv ⟨A, hA⟩
    have h2 := hcv ⟨B, hB⟩
    exact hc ⟨A, hA⟩ ⟨B, hB⟩ (Or.inl hAB) (h1.symm.trans (he.trans h2))
  -- the numbers of the labels are bounded, because there are finitely many sign vectors
  obtain ⟨T, hT⟩ : ∃ T, ∀ X, Vec n X → lab n k c' X < T := by
    refine ⟨((Finset.Icc 1 n).powerset ×ˢ (Finset.Icc 1 n).powerset).sup (lab n k c') + 1, fun X hX => Nat.lt_succ_of_le ?_⟩
    apply Finset.le_sup (f := lab n k c')
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
    exact ⟨fun x hx => Finset.mem_Icc.mpr (hX.2.2 x (Or.inl hx)), fun x hx => Finset.mem_Icc.mpr (hX.2.2 x (Or.inr hx))⟩
  obtain ⟨Z, hZ1, hZ2, hZ3, hZ4⟩ := fan (n := n) (N := T) (fs n) (lab n k c') hT (fun X hX => fs_swap hX)
    (fun X hX => lab_swap c' hX) (fun X Y hX hY hXY he => lab_ok hk hcp hX hY hXY he)
  obtain ⟨t, ht⟩ : ∃ t, t = n - 2 * k + 2 := ⟨_, rfl⟩
  rw [← ht]
  -- the number of `Z i` is at least `i`
  have hge : ∀ i, i < n → i ≤ lab n k c' (Z i) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact Nat.zero_le _
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := hZ3 i (i + 1) (Nat.lt_succ_self i) hi
      omega
  -- the last `t` vectors have at least `2k - 1` blocks
  have hbig : ∀ i, i < t → 2 * k ≤ alt n (Z (2 * k - 2 + i)) + 1 ∧
      lab n k c' (Z (2 * k - 2 + i)) = 2 * k - 2 + c' (vs (wd (Z (2 * k - 2 + i))) k) := by
    intro i hi
    have h1 := hge (2 * k - 2 + i) (by omega)
    have h2 := one_le_alt (hZ1 (2 * k - 2 + i) (by omega))
    have h3 : ¬ alt n (Z (2 * k - 2 + i)) ≤ 2 * k - 2 := by
      intro h3
      unfold lab at h1
      rw [ite_eq_left h3] at h1
      omega
    exact ⟨by omega, by unfold lab; rw [ite_eq_right h3]⟩
  -- two of them whose indices have different parity
  have key : ∀ i j, i < t → j < t → (i + j) % 2 = 1 → Z (2 * k - 2 + i) ≤ Z (2 * k - 2 + j) →
      (IsV n k (vs (wd (Z (2 * k - 2 + i))) k) ∧ IsV n k (vs (wd (Z (2 * k - 2 + j))) k)) ∧
        Arrow (vs (wd (Z (2 * k - 2 + j))) k) (vs (wd (Z (2 * k - 2 + i))) k) := by
    intro i j hi hj hij hle
    have hX := hZ1 (2 * k - 2 + i) (by omega)
    have hY := hZ1 (2 * k - 2 + j) (by omega)
    have hne : fs n (Z (2 * k - 2 + i)) ≠ fs n (Z (2 * k - 2 + j)) := by
      rw [hZ4 (2 * k - 2 + i) (by omega), hZ4 (2 * k - 2 + j) (by omega)]
      intro h1
      have h2 := decide_eq_decide.mp h1
      omega
    exact ⟨isV_vs hX hY hle hne (hbig i hi).1 (hbig j hj).1,
      arrow_vs (T := n + 1) (wd_mono hY.1 hle) hne hk (hbig i hi).1 (hbig j hj).1⟩
  have hvert : ∀ i, i < t → IsV n k (vs (wd (Z (2 * k - 2 + i))) k) := by
    intro i hi
    obtain ⟨j, hj, hij⟩ : ∃ j, j < t ∧ (i + j) % 2 = 1 := by
      rcases Nat.eq_zero_or_pos i with h1 | h1
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨i - 1, by omega, by omega⟩
    rcases hZ2 (2 * k - 2 + i) (2 * k - 2 + j) (by omega) (by omega) with h1 | h1
    · exact (key i j hi hj hij h1).1.1
    · exact (key j i hj hi (by omega) h1).1.2
  obtain ⟨w, hw⟩ : ∃ w : ℕ → Vtx n k, ∀ i, i < t → (w i).1 = vs (wd (Z (2 * k - 2 + i))) k := by
    refine ⟨fun i => if h : i < t then ⟨vs (wd (Z (2 * k - 2 + i))) k, hvert i h⟩
      else ⟨vs (wd (Z (2 * k - 2 + 0))) k, hvert 0 (by omega)⟩, fun i hi => ?_⟩
    have h1 : (if h : i < t then (⟨vs (wd (Z (2 * k - 2 + i))) k, hvert i h⟩ : Vtx n k)
        else ⟨vs (wd (Z (2 * k - 2 + 0))) k, hvert 0 (by omega)⟩) = ⟨vs (wd (Z (2 * k - 2 + i))) k, hvert i hi⟩ :=
      dite_eq_left hi
    exact congrArg Subtype.val h1
  have hcw : ∀ i, i < t → lab n k c' (Z (2 * k - 2 + i)) = 2 * k - 2 + c (w i) := by
    intro i hi
    rw [(hbig i hi).2, ← hw i hi, hcv]
  refine ⟨w, fun i j hij hj => ?_, fun i j hi hj hij => ?_⟩
  · have h1 := hZ3 (2 * k - 2 + i) (2 * k - 2 + j) (by omega) (by omega)
    rw [hcw i (by omega), hcw j hj] at h1
    omega
  · show Arrow (w i).1 (w j).1 ∨ Arrow (w j).1 (w i).1
    rw [hw i hi, hw j hj]
    rcases hZ2 (2 * k - 2 + i) (2 * k - 2 + j) (by omega) (by omega) with h1 | h1
    · exact Or.inr (key i j hi hj hij h1).2
    · exact Or.inl (key j i hj hi (by omega) h1).2

/-- **Corollary 10.8 (1) of the note.** -/
theorem lg_local : stmt_lg_local := by
  intro n k hk hn c hc
  obtain ⟨w, hw1, hw2⟩ := lg_zigzag n k hk hn c hc
  obtain ⟨t, ht⟩ : ∃ t, t = n - 2 * k + 2 := ⟨_, rfl⟩
  rw [← ht] at hw1 hw2
  refine ⟨w 1, ?_⟩
  -- the indices `1` and `0, 2, 4, …`
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = insert 1 ((Finset.range ((t + 1) / 2)).image (fun i => 2 * i)) := ⟨_, rfl⟩
  have hSt : ∀ i ∈ S, i < t := by
    intro i hi
    rw [hS, Finset.mem_insert, Finset.mem_image] at hi
    rcases hi with h1 | ⟨j, hj, h1⟩
    · omega
    · have h2 := Finset.mem_range.mp hj
      omega
  have hcard : S.card = (t + 1) / 2 + 1 := by
    have h1 : (1 : ℕ) ∉ (Finset.range ((t + 1) / 2)).image (fun i => 2 * i) := by
      rw [Finset.mem_image]
      rintro ⟨j, -, hj⟩
      omega
    have h2 : Function.Injective (fun i : ℕ => 2 * i) := by
      intro i j h
      have h3 : 2 * i = 2 * j := h
      omega
    rw [hS, Finset.card_insert_of_notMem h1, Finset.card_image_of_injective _ h2, Finset.card_range]
  have hinj : Set.InjOn (fun i => c (w i)) (S : Set ℕ) := by
    intro i hi j hj h
    have h1 : c (w i) = c (w j) := h
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h2 | h2
    · have h3 := hw1 i j h2 (hSt j (Finset.mem_coe.mp hj))
      omega
    · have h3 := hw1 j i h2 (hSt i (Finset.mem_coe.mp hi))
      omega
  have hsub : ((S.image (fun i => c (w i)) : Finset ℕ) : Set ℕ) ⊆ {m | ∃ B, (B = w 1 ∨ (LG n k).Adj (w 1) B) ∧ c B = m} := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hm)
    have hit := hSt i hi
    rw [hS, Finset.mem_insert, Finset.mem_image] at hi
    rcases hi with rfl | ⟨j, hj, rfl⟩
    · exact ⟨w 1, Or.inl rfl, rfl⟩
    · exact ⟨w (2 * j), Or.inr (hw2 1 (2 * j) (by omega) hit (by omega)), rfl⟩
  have h1 := Set.encard_le_encard hsub
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injOn hinj, hcard] at h1
  rw [show (n - 2 * k + 3) / 2 + 1 = (t + 1) / 2 + 1 by omega]
  exact h1

end SGCrit.Ordered
