import SGCrit.SpecF
import SGCrit.QGXG.Low.Bd
import SGCrit.QGXG.Low.Sign

/-!
# `XG(n,k)` has no proper colouring with `n - 2k + 1` colours

This is the lower bound in Proposition 9.16 of version 7 of the note.

Let `c` be a proper colouring of `XG(n,k)`, `n ≥ 2k + 1`, `k ≥ 1`. It is also a proper colouring of `XG(m,k)` for `m ≤ n` (Lemma
9.3 of the note), so the function `sg` of `SGCrit.QGXG.Low.Sign` satisfies `dd sg = sg + sw sg` on the chains `H(m,k)`,
`m ≤ n`. With `HF_bd` the sum of `sg` over `Z(m,k)` is the same for `m = 2k, …, n`; for `m = 2k` it is `1`. With `n - 2k + 1`
colours, `sg` vanishes on every simplex of `Z(n,k)` (`sg_zero`), because such a simplex has `n - 2k + 1` entries, black and
white ones. This is a contradiction.

The bound is part of [KS2, Theorem 1.1]. In [KS2, Section 4] it is deduced from Stiebitz's theorem on generalised Mycielski
graphs. T. Müller and M. Stehlík (*Generalised Mycielski graphs and the Borsuk–Ulam theorem*, Electron. J. Combin. 26(4)
(2019) #P4.8) gave a discrete proof of Stiebitz's theorem, with the version of Ky Fan's lemma by T. Prescott and F. E. Su
(J. Combin. Theory Ser. A 111 (2005) 257–265) for triangulated spheres that are built up from hemispheres. The proof here is
direct and uses the same method, with the same change of the signs by `(-1)^{c(x)}`: the chains `H(n,k)` take the place of the
hemispheres. They follow the recursion of the complexes of [KS17, Section 4], but the collar is subdivided in another order, so
their simplices need not be faces of these complexes. In [KS17] the lower bound for `QG(n,k)` is proved by topology.
-/

namespace SGCrit.QGXG.Low

theorem almostInter_add {n k : ℕ} {x y : Finset ℕ} (h : AlmostInter n k x y) (i : ℕ) : AlmostInter (n + i) k x y := by
  induction i with
  | zero => exact h
  | succ i ih => exact almostInter_succ ih

/-- The sum of `sg` over `Z(2k+j,k)` is `1`, for `j ≤ e`, if `c` separates the almost-interlacing pairs of `C_{2k+e}`. -/
theorem sum_sg {k e N : ℕ} (hk : 1 ≤ k) {c : Finset ℕ → ℕ} (hc : ∀ x, c x < N)
    (hadj : ∀ x y, AlmostInter (2 * k + e) k x y → c x ≠ c y) (j : ℕ) (hj : j ≤ e) :
    HF k j (sg c N) + HF k j (sw (sg c N)) = 1 := by
  induction j with
  | zero =>
    have h1 := sg_dd hc (a := [Od k]) (b := []) (fun x _ y hy => absurd hy List.not_mem_nil)
    rw [HF_zero, HF_zero, ← h1]
    show sg c N [] [] + 0 + 0 = 1
    rw [sg_nil, add_zero, add_zero]
  | succ j ih =>
    have h1 := HF_bd k j (sg c N) (sg_nd hc)
    rw [ih (by omega)] at h1
    have h2 : HF k (j + 1) (dd (sg c N)) = HF k (j + 1) (fun a b => sg c N a b + sw (sg c N) a b) := by
      refine HF_congr_Ai hk (fun a b hab => sg_dd hc (fun x hx y hy => ?_))
      have h3 := almostInter_add (hab.2.2.2 x hx y hy).1 (e - (j + 1))
      rw [show 2 * k + j + 1 + (e - (j + 1)) = 2 * k + e by omega] at h3
      exact hadj x y h3
    rw [h2, HF_add] at h1
    exact h1

/-- **`XG(n,k)` has no proper colouring with `n - 2k + 1` colours**, for `k ≥ 1` and `n ≥ 2k + 1`. -/
theorem not_colorable {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) : ¬ (XG n k).Colorable (n - 2 * k + 1) := by
  classical
  rintro ⟨C⟩
  obtain ⟨d, rfl⟩ : ∃ d, n = 2 * k + (d + 1) := ⟨n - (2 * k + 1), by omega⟩
  obtain ⟨c, hc1⟩ : ∃ c : Finset ℕ → ℕ, ∀ x, c x = if h : IsV (2 * k + (d + 1)) k x then (C ⟨x, h⟩).val else 0 :=
    ⟨_, fun _ => rfl⟩
  have hc : ∀ x, c x < d + 2 := by
    intro x
    rw [hc1]
    split_ifs with h
    · have := (C ⟨x, h⟩).isLt
      omega
    · omega
  have hadj : ∀ x y, AlmostInter (2 * k + (d + 1)) k x y → c x ≠ c y := by
    intro x y h
    have hx := h.1.1
    have hy := h.1.2.1
    have hne : (⟨x, hx⟩ : Vtx (2 * k + (d + 1)) k) ≠ ⟨y, hy⟩ := by
      intro e
      have e2 : x = y := congrArg Subtype.val e
      subst e2
      obtain ⟨z, hz⟩ := hx.nonempty hk
      exact Finset.disjoint_left.mp h.1.2.2 hz hz
    have hA : (XG (2 * k + (d + 1)) k).Adj ⟨x, hx⟩ ⟨y, hy⟩ := ⟨hne, h⟩
    rw [hc1, hc1, dite_eq_left hx, dite_eq_left hy]
    exact fun e => C.valid hA (Fin.ext e)
  have h1 := sum_sg hk hc hadj (d + 1) le_rfl
  have z1 : HF k (d + 1) (sg c (d + 2)) = 0 := HF_supp k d _ hk (fun a b hab => sg_zero hc hab.2.1 (by
    have := hab.2.2.1
    omega))
  have z2 : HF k (d + 1) (sw (sg c (d + 2))) = 0 := HF_supp k d _ hk (fun a b hab => sg_zero hc hab.1 (by
    have := hab.2.2.1
    omega))
  rw [z1, z2, add_zero] at h1
  exact absurd h1 (by decide)

end SGCrit.QGXG.Low
