import SGCrit.BorsukHom
import SGCrit.SixE
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.SuccPred.ENat

/-!
# The named inputs from the Borsuk graph bound

* `ST20_strong_BU : stmt_ST20_strong` ([ST20, Theorem 20], second part, via Proposition 19 and `BorsukGraphBound`),
  and `ST20_chromatic_BU : stmt_ST20_chromatic` (with the colouring `sg_colorable`, the chromatic number is exactly
  `n - 2k + 2`).
* `schrijver_BU : stmt_schrijver` (Schrijver's theorem, the named input `premise_LS` for all `n ≥ 2k ≥ 2`).
* `ST20_BU : stmt_ST20` (the named input `premise_ST20` for all `n, k`), using also the colouring of `SG(n,k)` with
  `n - 2k + 2` colours (`sg_colorable`).
* `critical_BU`, `thm12_BU`, `thm13_BU`: Theorems 1.1, 1.2 and 1.3 with `BorsukGraphBound` as the only named input.
-/

namespace SGCrit

/-- `SGminus n k V₀` is a subgraph of `SG(n,k)`. -/
theorem SGminus_le (n k : ℕ) (V₀ : SGVert n k) : SGminus n k V₀ ≤ SG n k :=
  SimpleGraph.deleteEdges_le _

/-- [ST20, Theorem 20], second part, from the Borsuk graph bound. -/
theorem ST20_strong_BU : stmt_ST20_strong := by
  intro hBU n k hk hn V₀
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 * k := ⟨n - 2 * k, by omega⟩
  have e : d + 2 * k - 2 * k + 1 = d + 1 := by omega
  rw [e]
  intro hcol
  obtain ⟨ε, hε, ⟨φ⟩⟩ := exists_hom (d := d) (k := k) hk V₀
  obtain ⟨C⟩ := hcol
  exact hBU d ε hε ⟨C.comp φ⟩

/-- `SG(n,k)` has a vertex for `n ≥ 2k ≥ 2`. -/
theorem exists_vert (n k : ℕ) (hk : 1 ≤ k) (hn : 2 * k ≤ n) : Nonempty (SGVert n k) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 * k := ⟨n - 2 * k, by omega⟩
  have hx : (EuclideanSpace.single 0 1 : Euc d) ≠ 0 := by
    intro h
    have h1 := congrArg (fun v : Euc d => v 0) h
    simp at h1
  obtain ⟨V, -, -, -, -, -⟩ := gale d k hk _ hx
  exact ⟨V⟩

/-- Schrijver's theorem from the Borsuk graph bound. -/
theorem schrijver_BU : stmt_schrijver := by
  intro hBU n k hk hn hcol
  obtain ⟨V₀⟩ := exists_vert n k hk hn
  exact ST20_strong_BU hBU n k hk hn V₀ (hcol.mono_left (SGminus_le n k V₀))

/-- The colouring `U ↦ min(min U, n - 2k + 1)` of `SG(n,k)` with `n - 2k + 2` colours (for `k ≥ 1`, `2k ≤ n`). -/
theorem sg_colorable (n k : ℕ) (hk : 1 ≤ k) (hn : 2 * k ≤ n) : (SG n k).Colorable (n - 2 * k + 2) := by
  classical
  have hne : ∀ U : SGVert n k, U.1.Nonempty := fun U => by
    rw [← Finset.card_pos, U.2.1]
    omega
  let col : SGVert n k → Fin (n - 2 * k + 2) := fun U =>
    ⟨min (U.1.min' (hne U)).val (n - 2 * k + 1), by omega⟩
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  intro U W hUW heq
  obtain ⟨-, hdisj⟩ := hUW
  have heq' : min (U.1.min' (hne U)).val (n - 2 * k + 1) = min (W.1.min' (hne W)).val (n - 2 * k + 1) :=
    congrArg Fin.val heq
  by_cases hU : (U.1.min' (hne U)).val < n - 2 * k + 1
  · have hW : (W.1.min' (hne W)).val < n - 2 * k + 1 := by
      by_contra hc
      rw [min_eq_left hU.le, min_eq_right (not_lt.1 hc)] at heq'
      omega
    rw [min_eq_left hU.le, min_eq_left hW.le] at heq'
    have hmeq : U.1.min' (hne U) = W.1.min' (hne W) := Fin.ext heq'
    exact Finset.disjoint_left.1 hdisj (U.1.min'_mem (hne U)) (hmeq ▸ W.1.min'_mem (hne W))
  · have hW : ¬ (W.1.min' (hne W)).val < n - 2 * k + 1 := by
      intro hc
      rw [min_eq_right (not_lt.1 hU), min_eq_left hc.le] at heq'
      omega
    have hsub : U.1 ∪ W.1 ⊆ Finset.Ici (⟨n - 2 * k + 1, by omega⟩ : Fin n) := by
      intro i hi
      rw [Finset.mem_Ici, Fin.le_def]
      rcases Finset.mem_union.1 hi with h | h
      · have h' : (U.1.min' (hne U)).val ≤ i.val := Fin.le_def.1 (U.1.min'_le i h)
        show n - 2 * k + 1 ≤ i.val
        omega
      · have h' : (W.1.min' (hne W)).val ≤ i.val := Fin.le_def.1 (W.1.min'_le i h)
        show n - 2 * k + 1 ≤ i.val
        omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, U.2.1, W.2.1, Fin.card_Ici] at hcard
    simp only at hcard
    omega

/-- [ST20, Theorem 20], second part, as stated there: the chromatic number of `SGminus n k V₀` is `n - 2k + 2`. -/
theorem ST20_chromatic_BU : stmt_ST20_chromatic := by
  intro hBU n k hk hn V₀
  apply le_antisymm
  · exact ((sg_colorable n k hk hn).mono_left (SGminus_le n k V₀)).chromaticNumber_le
  · have hnc := ST20_strong_BU hBU n k hk hn V₀
    have h1 : ¬ (SGminus n k V₀).chromaticNumber ≤ ((n - 2 * k + 1 : ℕ) : ℕ∞) := fun h =>
      hnc (SimpleGraph.chromaticNumber_le_iff_colorable.mp h)
    have h2 : ((n - 2 * k + 1 : ℕ) : ℕ∞) < (SGminus n k V₀).chromaticNumber := not_le.mp h1
    have e : ((n - 2 * k + 2 : ℕ) : ℕ∞) = ((n - 2 * k + 1 : ℕ) : ℕ∞) + 1 := by
      push_cast
      ring
    rw [e]
    exact (ENat.add_one_le_iff (ENat.natCast_ne_top _)).2 h2

/-- [ST20, Theorem 20] from the Borsuk graph bound: no non-interlacing edge of `SG(n,k)` is critical. -/
theorem ST20_BU : stmt_ST20 := by
  intro hBU n k V W hadj hnot hcrit
  obtain ⟨hVW, hdisj⟩ := hadj
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exfalso
      apply hVW
      apply Subtype.ext
      rw [Finset.card_eq_zero.mp (V.2.1.trans h0), Finset.card_eq_zero.mp (W.2.1.trans h0)]
    · exact h0
  have hkn : 2 * k ≤ n := by
    have h1 := Finset.card_le_univ (V.1 ∪ W.1)
    rw [Finset.card_union_of_disjoint hdisj, V.2.1, W.2.1, Fintype.card_fin] at h1
    omega
  have hsub : SGminus n k V ≤ (SG n k).deleteEdges {s(V, W)} := by
    apply SimpleGraph.deleteEdges_anti
    intro e he
    rw [Set.mem_singleton_iff] at he
    exact ⟨W, he, hnot⟩
  have hnc : ¬ ((SG n k).deleteEdges {s(V, W)}).Colorable (n - 2 * k + 1) := fun h =>
    ST20_strong_BU hBU n k hk hkn V (h.mono_left hsub)
  have hG : (SG n k).chromaticNumber ≤ ((n - 2 * k + 2 : ℕ) : ℕ∞) :=
    (sg_colorable n k hk hkn).chromaticNumber_le
  unfold IsCriticalEdge at hcrit
  have h1 : ((SG n k).deleteEdges {s(V, W)}).chromaticNumber < ((n - 2 * k + 1 : ℕ) : ℕ∞) + 1 := by
    have e : ((n - 2 * k + 2 : ℕ) : ℕ∞) = ((n - 2 * k + 1 : ℕ) : ℕ∞) + 1 := by
      push_cast
      ring
    rw [← e]
    exact lt_of_lt_of_le hcrit hG
  have h2 := (ENat.lt_add_one_iff (ENat.natCast_ne_top _)).1 h1
  exact hnc (SimpleGraph.chromaticNumber_le_iff_colorable.mp h2)

/-- Theorem 1.1 with the Borsuk graph bound as its only named input. -/
theorem critical_BU : stmt_critical_BU := by
  intro hBU n k V W hreg hadj
  exact critical_of_SchrijverBound (schrijver_BU hBU) n k V W hreg hadj

/-- Theorem 1.2 with the Borsuk graph bound as its only named input. -/
theorem thm12_BU : stmt_thm12_BU := by
  intro hBU k hk V W hadj
  exact thm12 k hk (schrijver_BU hBU (2 * k + 3) k hk (by omega)) (ST20_BU hBU (2 * k + 3) k) V W hadj

/-- Theorem 1.3 with the Borsuk graph bound as its only named input. -/
theorem thm13_BU : stmt_thm13_BU := by
  intro hBU k hk V W hadj
  exact thm13 k hk (schrijver_BU hBU (2 * k + 4) k (by omega) (by omega)) (ST20_BU hBU (2 * k + 4) k) V W hadj

end SGCrit
