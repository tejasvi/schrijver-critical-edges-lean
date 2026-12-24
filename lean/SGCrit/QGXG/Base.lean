import SGCrit.QGXG.L4c

/-!
# Section 9: base cases and the vertex property of `g_m`

* `almostInter_one`: every pair of `1`-sets is almost-interlacing (two distinct singletons interlace).
* `almostInter_odd`: every pair of `SG(2k+1,k)` is almost-interlacing (it is interlacing: the union misses one element
  of `C_{2k+1}`, and the remaining elements form a path whose consecutive elements lie in different sets).
* `g_isV`: `g_m` maps `V(m - 2, k)` into `V(m, k + 1)` ([KS17, Lemma 5], proved here).
-/

namespace SGCrit.QGXG

theorem cs_nil (n k : ℕ) (A B : Finset ℕ) : CS n k A B [] :=
  ⟨List.Pairwise.nil, List.Pairwise.nil, fun _ h => absurd h List.not_mem_nil,
    fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
    fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩

theorem F_nil (A B : Finset ℕ) (z : ℕ) : F A B [] z = ind A z + rk (A ∪ B) z := by
  simp [F, cD, cC]

/-- Along a run `[a, b] ⊆ S` on which `f` keeps its parity from each element to the next, `f(a) ≡ f(b)`. -/
theorem par_run {S : Finset ℕ} {f : ℕ → ℕ} (hstep : ∀ z, z ∈ S → z + 1 ∈ S → f (z + 1) % 2 = f z % 2) :
    ∀ (d a : ℕ), (∀ z, a ≤ z → z ≤ a + d → z ∈ S) → f (a + d) % 2 = f a % 2 := by
  intro d
  induction d with
  | zero => intro a _; rfl
  | succ d ih =>
    intro a hrun
    have h1 := ih a (fun z h1 h2 => hrun z h1 (by omega))
    have h2 := hstep (a + d) (hrun _ (by omega) (by omega)) (hrun _ (by omega) (by omega))
    rw [show a + (d + 1) = a + d + 1 by omega, h2, h1]

/-- Every pair of `1`-sets is almost-interlacing. -/
theorem almostInter_one {n : ℕ} {A B : Finset ℕ} (hp : IsPair n 1 A B) : AlmostInter n 1 A B := by
  refine ⟨hp, [], cs_nil n 1 A B, (altOK_iff_F hp (cs_nil n 1 A B)).mpr ?_⟩
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hp.1.2.1
  obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hp.2.1.2.1
  have hab : a ≠ b := by
    intro h
    exact Finset.disjoint_left.mp hp.2.2 (Finset.mem_singleton_self a) (h ▸ Finset.mem_singleton_self b)
  have hS : ({a} : Finset ℕ) ∪ {b} = {a, b} := rfl
  have hab_eq : F {a} {b} [] a % 2 = F {a} {b} [] b % 2 := by
    rw [F_nil, F_nil]
    have hi : ind {a} a = 1 := by simp [ind]
    have hi' : ind {a} b = 0 := by simp [ind, Ne.symm hab]
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · have h1 : rk ({a} ∪ {b}) a = 1 := rk_min (by simp) (by intro s hs; simp at hs; omega)
      have h2 : rk ({a} ∪ {b}) b = 2 := by
        rw [rk_max (by intro s hs; simp at hs; omega)]
        rw [hS, Finset.card_pair hab]
      omega
    · have h1 : rk ({a} ∪ {b}) a = 2 := by
        rw [rk_max (by intro s hs; simp at hs; omega)]
        rw [hS, Finset.card_pair hab]
      have h2 : rk ({a} ∪ {b}) b = 1 := rk_min (by simp) (by intro s hs; simp at hs; omega)
      omega
  intro x hx y hy
  simp only [Finset.mem_union, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega

/-- Every pair of `SG(2k+1,k)` is almost-interlacing. -/
theorem almostInter_odd {k : ℕ} (hk : 1 ≤ k) {A B : Finset ℕ} (hp : IsPair (2 * k + 1) k A B) :
    AlmostInter (2 * k + 1) k A B := by
  refine ⟨hp, [], cs_nil _ k A B, (altOK_iff_F hp (cs_nil _ k A B)).mpr ?_⟩
  obtain ⟨⟨hAr, hAk, hAs, hAw⟩, ⟨hBr, hBk, hBs, hBw⟩, hdisj⟩ := hp
  set N := 2 * k + 1 with hN
  have hcard : (A ∪ B).card = 2 * k := by rw [Finset.card_union_of_disjoint hdisj, hAk, hBk]; omega
  have hSsub : A ∪ B ⊆ Finset.Icc 1 N := by
    intro z hz
    rw [Finset.mem_Icc]
    rcases Finset.mem_union.mp hz with h | h
    · exact hAr z h
    · exact hBr z h
  -- the missing element `w`
  obtain ⟨w, hwI, hwS⟩ : ∃ w ∈ Finset.Icc 1 N, w ∉ A ∪ B := by
    apply Finset.exists_mem_notMem_of_card_lt_card
    rw [hcard, Nat.card_Icc]
    omega
  rw [Finset.mem_Icc] at hwI
  have hall : ∀ z, 1 ≤ z → z ≤ N → z ≠ w → z ∈ A ∪ B := by
    have hsub : A ∪ B ⊆ (Finset.Icc 1 N).erase w := by
      intro z hz
      exact Finset.mem_erase.mpr ⟨fun h => hwS (h ▸ hz), hSsub hz⟩
    have heq : A ∪ B = (Finset.Icc 1 N).erase w := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [Finset.card_erase_of_mem (Finset.mem_Icc.mpr hwI), Nat.card_Icc, hcard]
      omega
    intro z h1 h2 hzw
    rw [heq]
    exact Finset.mem_erase.mpr ⟨hzw, Finset.mem_Icc.mpr ⟨h1, h2⟩⟩
  have hpos : ∀ s ∈ A ∪ B, 1 ≤ s := fun s hs => (Finset.mem_Icc.mp (hSsub hs)).1
  have hle : ∀ s ∈ A ∪ B, s ≤ N := fun s hs => (Finset.mem_Icc.mp (hSsub hs)).2
  -- consecutive elements keep the parity of `F`
  have hstep : ∀ z, z ∈ A ∪ B → z + 1 ∈ A ∪ B → F A B [] (z + 1) % 2 = F A B [] z % 2 := by
    intro z hz hz1
    rw [F_nil, F_nil, rk_gap_lt (x := z) hz1 (by omega) (by intro s _ h; omega)]
    have hdiff : ind A (z + 1) + ind A z = 1 := by
      unfold ind
      rcases Finset.mem_union.mp hz with h | h
      · have h' : z + 1 ∉ A := hAs z h
        simp [h, h']
      · have h' : z ∉ A := fun h'' => Finset.disjoint_left.mp hdisj h'' h
        have h'' : z + 1 ∈ A := by
          rcases Finset.mem_union.mp hz1 with h3 | h3
          · exact h3
          · exact absurd h3 (hBs z h)
        simp [h', h'']
    omega
  have hrun := par_run hstep
  intro x hx y hy
  have hxr := hpos x hx
  have hxN := hle x hx
  have hyr := hpos y hy
  have hyN := hle y hy
  have hxw : x ≠ w := fun h => hwS (h ▸ hx)
  have hyw : y ≠ w := fun h => hwS (h ▸ hy)
  -- every element has the parity of `1` (if `w ≠ 1`) or of `N` (if `w ≠ N`)
  have toN : ∀ z ∈ A ∪ B, w < z → F A B [] z % 2 = F A B [] N % 2 := by
    intro z hz hwz
    have hz1 := hpos z hz
    have hzN := hle z hz
    have := hrun (N - z) z (fun u h1 h2 => hall u (by omega) (by omega) (by omega))
    rw [show z + (N - z) = N by have := hle z hz; omega] at this
    exact this.symm
  have to1 : ∀ z ∈ A ∪ B, z < w → F A B [] z % 2 = F A B [] 1 % 2 := by
    intro z hz hzw
    have hz1 := hpos z hz
    have hzN := hle z hz
    have := hrun (z - 1) 1 (fun u h1 h2 => hall u (by omega) (by omega) (by omega))
    rw [show 1 + (z - 1) = z by have := hpos z hz; omega] at this
    exact this
  by_cases hw1 : w = 1
  · rw [toN x hx (by omega), toN y hy (by omega)]
  · by_cases hwN : w = N
    · rw [to1 x hx (by omega), to1 y hy (by omega)]
    · -- the wrap: `N` and `1` are consecutive in `C_N`
      have h1S : 1 ∈ A ∪ B := hall 1 (le_refl 1) (by omega) (Ne.symm hw1)
      have hNS : N ∈ A ∪ B := hall N (by omega) (le_refl N) (Ne.symm hwN)
      have hwrap : F A B [] N % 2 = F A B [] 1 % 2 := by
        rw [F_nil, F_nil, rk_max hle, hcard, rk_min h1S hpos]
        have hdiff : ind A N + ind A 1 = 1 := by
          unfold ind
          rcases Finset.mem_union.mp h1S with h | h
          · have h' : N ∉ A := fun h'' => hAw ⟨h'', h⟩
            simp [h, h']
          · have h' : 1 ∉ A := fun h'' => Finset.disjoint_left.mp hdisj h'' h
            have h'' : N ∈ A := by
              rcases Finset.mem_union.mp hNS with h3 | h3
              · exact h3
              · exact absurd ⟨h3, h⟩ hBw
            simp [h', h'']
        omega
      have hx' : F A B [] x % 2 = F A B [] 1 % 2 := by
        rcases Nat.lt_or_gt_of_ne hxw with h | h
        · exact to1 x hx h
        · rw [toN x hx h, hwrap]
      have hy' : F A B [] y % 2 = F A B [] 1 % 2 := by
        rcases Nat.lt_or_gt_of_ne hyw with h | h
        · exact to1 y hy h
        · rw [toN y hy h, hwrap]
      rw [hx', hy']

/-- `g_m` maps `V(m - 2, k)` into `V(m, k + 1)` ([KS17, Lemma 5]). -/
theorem g_isV {m k : ℕ} (hm : 3 ≤ m) {Y : Finset ℕ} (hY : IsV (m - 2) k Y) : IsV m (k + 1) (g m Y) := by
  obtain ⟨hYr, hYk, hYs, hYw⟩ := hY
  have hsh_ge : ∀ z ∈ shift Y, 2 ≤ z := fun z hz => shift_ge_two (fun y hy => (hYr y hy).1) hz
  have hsh_le : ∀ z ∈ shift Y, z ≤ m - 1 := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_shift.mp hz
    have := (hYr y hy).2
    omega
  have hsh_s : ∀ z ∈ shift Y, z + 1 ∉ shift Y := by
    intro z hz hz1
    obtain ⟨y, hy, rfl⟩ := mem_shift.mp hz
    exact hYs y hy (succ_mem_shift.mp hz1)
  unfold g
  split_ifs with hm2
  · -- `m - 2 ∈ Y`: add `1`
    have h1Y : 1 ∉ Y := fun h => hYw ⟨hm2, h⟩
    have h1sh : 1 ∉ shift Y := fun h => by have := hsh_ge 1 h; omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · omega
      · have := hsh_ge z hz
        have := hsh_le z hz
        omega
    · rw [Finset.card_insert_of_notMem h1sh, card_shift, hYk]
    · intro z hz hz1
      rcases Finset.mem_insert.mp hz with rfl | hz
      · rcases Finset.mem_insert.mp hz1 with h | h
        · omega
        · exact h1Y (succ_mem_shift.mp h)
      · rcases Finset.mem_insert.mp hz1 with h | h
        · have := hsh_ge z hz
          omega
        · exact hsh_s z hz h
    · rintro ⟨h, -⟩
      rcases Finset.mem_insert.mp h with h | h
      · omega
      · have := hsh_le m h
        omega
  · -- `m - 2 ∉ Y`: add `m`
    have hmsh : m ∉ shift Y := fun h => by have := hsh_le m h; omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · omega
      · have := hsh_ge z hz
        have := hsh_le z hz
        omega
    · rw [Finset.card_insert_of_notMem hmsh, card_shift, hYk]
    · intro z hz hz1
      rcases Finset.mem_insert.mp hz with rfl | hz
      · rcases Finset.mem_insert.mp hz1 with h | h
        · omega
        · have := hsh_le _ h
          omega
      · rcases Finset.mem_insert.mp hz1 with h | h
        · -- `z = m - 1`, so `m - 2 ∈ Y`
          have hz' : z = m - 1 := by omega
          rw [hz'] at hz
          exact hm2 (by rw [show m - 2 = m - 1 - 1 by omega]; exact (succ_mem_shift.mp
            (by rw [show m - 1 - 1 + 1 = m - 1 by omega]; exact hz)))
        · exact hsh_s z hz h
    · rintro ⟨-, h⟩
      rcases Finset.mem_insert.mp h with h | h
      · omega
      · have := hsh_ge 1 h
        omega

end SGCrit.QGXG
