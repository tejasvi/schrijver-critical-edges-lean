import SGCrit.Fan.Chain
import SGCrit.Fan.Blocks
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sets

/-!
# The lower bounds of Schrijver and of Simonyi and Tardos

Let `c` give a number to every vertex of `SG(n,k)` such that disjoint vertices with the same number have number `0`, and the
two ends of an interlacing edge have different numbers. Then some vertex has a number larger than `n - 2k`
(`not_colorable`). For a proper colouring of `SG(n,k)` with `n - 2k + 1` colours this gives Schrijver's bound, and for a
proper colouring of the graph obtained by deleting the non-interlacing edges at one vertex `V₀`, with the colours permuted so
that `V₀` has colour `0`, it gives [ST20, Theorem 20] (`SGCrit.Fan.Thms`).

Proof. A sign vector `(P, N)` with fewer than `2k` sign blocks gets the number of its blocks as level and its last sign as
sign. Otherwise it contains an interlacing edge (`exists_pair`), so the largest number `q` of a vertex contained in `P` or in
`N` is positive and occurs on one side only: the level is `2k - 1 + q` and the sign is that side. The sign is antisymmetric,
the level never decreases along the order, and comparable sign vectors of the same level have the same sign. By
`exists_level` some level is at least `n`, so `q ≥ n - 2k + 1` occurs.

This is the labelling of F. Meunier's short combinatorial proof of Schrijver's theorem (*The chromatic number of
almost stable Kneser hypergraphs*, J. Combin. Theory Ser. A 118 (2011) 1820–1828; Section 4 of arXiv:0912.4748), with
the last sign in place of the first and the largest colour in place of the smallest; that proof uses Tucker's lemma, this
one the parity lemma of `SGCrit.Fan.Chain`. Giving `V₀` the colour `0` yields [ST20, Theorem 20] too. The first
combinatorial proofs of the bounds for Kneser graphs and for Schrijver graphs are due to J. Matoušek (*A combinatorial
proof of Kneser's conjecture*, Combinatorica 24 (2004) 163–170) and G. M. Ziegler (*Generalized Kneser coloring
theorems with combinatorial proofs*, Invent. Math. 147 (2002) 671–691).
-/

namespace SGCrit.Fan

variable {n k : ℕ}

/-- `SG(n,k)` has finitely many vertices. -/
noncomputable instance fintypeSGVert : Fintype (SGVert n k) := by
  classical
  exact Subtype.fintype _

open Classical in
/-- The largest number of a vertex contained in `P` (`0` if there is none). -/
noncomputable def mx (c : SGVert n k → ℕ) (P : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter (fun U : SGVert n k => U.1 ⊆ P)).sup c

theorem le_mx (c : SGVert n k → ℕ) {P : Finset (Fin n)} {U : SGVert n k} (h : U.1 ⊆ P) : c U ≤ mx c P := by
  unfold mx
  exact Finset.le_sup (f := c) (Finset.mem_filter.mpr ⟨Finset.mem_univ U, h⟩)

theorem mx_le (c : SGVert n k → ℕ) {P : Finset (Fin n)} {B : ℕ} (h : ∀ U : SGVert n k, U.1 ⊆ P → c U ≤ B) :
    mx c P ≤ B := by
  unfold mx
  exact Finset.sup_le (fun U hU => h U (Finset.mem_filter.mp hU).2)

theorem mx_mono (c : SGVert n k → ℕ) {P P' : Finset (Fin n)} (h : P ⊆ P') : mx c P ≤ mx c P' :=
  mx_le c (fun _ hU => le_mx c (hU.trans h))

theorem exists_mx (c : SGVert n k → ℕ) {P : Finset (Fin n)} (h : mx c P ≠ 0) :
    ∃ U : SGVert n k, U.1 ⊆ P ∧ c U = mx c P := by
  by_contra hno
  apply h
  have h1 : mx c P ≤ mx c P - 1 := by
    apply mx_le
    intro U hU
    have h2 := le_mx c hU
    have h3 : c U ≠ mx c P := fun e => hno ⟨U, hU, e⟩
    omega
  omega

/-- The level of a sign vector. -/
noncomputable def lev (c : SGVert n k → ℕ) (P N : Finset (Fin n)) : ℕ :=
  if blk P N < 2 * k then blk P N else 2 * k - 1 + max (mx c P) (mx c N)

/-- The sign of a sign vector. -/
noncomputable def sgn (c : SGVert n k → ℕ) (P N : Finset (Fin n)) : Bool :=
  if blk P N < 2 * k then (st (wd P N) n).2 else decide (mx c N < mx c P)

section

variable {c : SGVert n k → ℕ} (hc : ∀ U W : SGVert n k, Disjoint U.1 W.1 → c U = c W → c U = 0)
  (hi : ∀ U W : SGVert n k, (SG n k).Adj U W → Interlacing U.1 W.1 → c U ≠ c W)

include hc in
theorem mx_eq_zero {A B : Finset (Fin n)} (hd : Disjoint A B) (h : mx c A = mx c B) : mx c A = 0 := by
  by_contra h0
  obtain ⟨U, hU, hU1⟩ := exists_mx c h0
  obtain ⟨W, hW, hW1⟩ := exists_mx c (h ▸ h0)
  have h1 := hc U W (Finset.disjoint_of_subset_left hU (Finset.disjoint_of_subset_right hW hd))
    (hU1.trans (h.trans hW1.symm))
  exact h0 (hU1.symm.trans h1)

include hi in
theorem max_pos_of_blk (hk : 1 ≤ k) {P N : Finset (Fin n)} (hd : Disjoint P N) (h : 2 * k ≤ blk P N) :
    1 ≤ max (mx c P) (mx c N) := by
  obtain ⟨V, W, hadj, hint, hV, hW⟩ := exists_pair hk hd h
  have h1 := le_mx c hV
  have h2 := le_mx c hW
  have h3 := hi V W hadj hint
  have h4 := le_max_left (mx c P) (mx c N)
  have h5 := le_max_right (mx c P) (mx c N)
  omega

include hc hi in
theorem mx_ne (hk : 1 ≤ k) {P N : Finset (Fin n)} (hd : Disjoint P N) (h : 2 * k ≤ blk P N) : mx c P ≠ mx c N := by
  intro e
  have h1 := mx_eq_zero hc hd e
  have h2 := max_pos_of_blk hi hk hd h
  rw [← e, h1] at h2
  exact absurd h2 (by decide)

theorem blk_swap {P N : Finset (Fin n)} (hd : Disjoint P N) : blk N P = blk P N :=
  (st_flip (wd_swap hd) n).1

include hc hi in
theorem sgn_swap (hk : 1 ≤ k) (P N : Finset (Fin n)) (hd : Disjoint P N) (hne : (P ∪ N).Nonempty) :
    sgn c N P = !sgn c P N := by
  unfold sgn
  rw [blk_swap hd]
  by_cases h : blk P N < 2 * k
  · rw [ite_eq_left h, ite_eq_left h]
    exact (st_flip (wd_swap hd) n).2 (one_le_blk hd hne)
  · rw [ite_eq_right h, ite_eq_right h]
    rcases lt_or_gt_of_ne (mx_ne hc hi hk hd (not_lt.mp h)) with h1 | h1
    · rw [decide_eq_true h1, decide_eq_false (not_lt.mpr h1.le)]
      rfl
    · rw [decide_eq_true h1, decide_eq_false (not_lt.mpr h1.le)]
      rfl

include hc hi in
theorem lev_mono (hk : 1 ≤ k) (P N P' N' : Finset (Fin n)) (hP : P ⊆ P') (hN : N ⊆ N') (hd : Disjoint P' N') :
    lev c P N < lev c P' N' ∨ (lev c P N = lev c P' N' ∧ sgn c P N = sgn c P' N') := by
  have hblk : blk P N < blk P' N' ∨ (blk P N = blk P' N' ∧ (st (wd P N) n).2 = (st (wd P' N') n).2) :=
    st_mono (wd_mono hP hN hd) n
  have hd0 : Disjoint P N := Finset.disjoint_of_subset_left hP (Finset.disjoint_of_subset_right hN hd)
  unfold lev sgn
  by_cases h' : blk P' N' < 2 * k
  · have h : blk P N < 2 * k := by rcases hblk with h1 | ⟨h1, -⟩ <;> omega
    rw [ite_eq_left h, ite_eq_left h', ite_eq_left h, ite_eq_left h']
    exact hblk
  · by_cases h : blk P N < 2 * k
    · rw [ite_eq_left h, ite_eq_right h']
      have h1 := max_pos_of_blk hi hk hd (not_lt.mp h')
      left
      omega
    · rw [ite_eq_right h, ite_eq_right h', ite_eq_right h, ite_eq_right h']
      have hp := mx_mono c hP
      have hn := mx_mono c hN
      have h1 := max_pos_of_blk hi hk hd0 (not_lt.mp h)
      rcases lt_or_gt_of_ne (mx_ne hc hi hk hd0 (not_lt.mp h)) with h2 | h2 <;>
        rcases lt_or_gt_of_ne (mx_ne hc hi hk hd (not_lt.mp h')) with h3 | h3
      · rw [max_eq_right h2.le, max_eq_right h3.le, decide_eq_false (not_lt.mpr h2.le),
          decide_eq_false (not_lt.mpr h3.le)]
        rcases Nat.lt_or_ge (mx c N) (mx c N') with h4 | h4
        · exact Or.inl (by omega)
        · exact Or.inr ⟨by omega, rfl⟩
      · -- the larger number passes from the side `N` to the side `P'`
        rw [max_eq_right h2.le, max_eq_left h3.le]
        left
        rcases Nat.lt_or_ge (mx c N) (mx c P') with h4 | h4
        · omega
        · omega
      · rw [max_eq_left h2.le, max_eq_right h3.le]
        left
        rcases Nat.lt_or_ge (mx c P) (mx c N') with h4 | h4
        · omega
        · omega
      · rw [max_eq_left h2.le, max_eq_left h3.le, decide_eq_true h2, decide_eq_true h3]
        rcases Nat.lt_or_ge (mx c P) (mx c P') with h4 | h4
        · exact Or.inl (by omega)
        · exact Or.inr ⟨by omega, rfl⟩

include hc hi in
/-- The lower bound: the numbers cannot all be at most `n - 2k`. -/
theorem not_colorable (hk : 1 ≤ k) (hn : 2 * k ≤ n) (hB : ∀ U, c U ≤ n - 2 * k) : False := by
  obtain ⟨P, N, hd, h⟩ := exists_level (σ := sgn c) (sgn_swap hc hi hk) (lev c)
    (fun P N P' N' hP hN hd _ => lev_mono hc hi hk P N P' N' hP hN hd) (fun P N hd hne => by
      unfold lev
      have h1 := one_le_blk hd hne
      by_cases h : blk P N < 2 * k
      · rw [ite_eq_left h]
        exact h1
      · rw [ite_eq_right h]
        omega) (by omega)
  have h1 := mx_le c (P := P) (fun U _ => hB U)
  have h2 := mx_le c (P := N) (fun U _ => hB U)
  have h3 := max_le h1 h2
  unfold lev at h
  by_cases h4 : blk P N < 2 * k
  · rw [ite_eq_left h4] at h
    omega
  · rw [ite_eq_right h4] at h
    omega

end

end SGCrit.Fan
