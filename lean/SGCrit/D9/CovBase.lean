import SGCrit.D9.Cova
import SGCrit.D9.Covb
import SGCrit.D9.Covc
import SGCrit.Shape.Zero
import Mathlib.Tactic.IntervalCases

/-! Every word with nine entries, sum `10` and an entry `0` is good, and so is every word with nine positive entries and sum `12`. -/

namespace SGCrit.D9

open SGCrit.Shape

theorem good10_0 (a : List ℕ) (hl : a.length = 8) (hs : a.sum = 10) : Good 10 (0 :: a) := by
  cases a with
  | nil => cases hl
  | cons y a =>
    rw [List.length_cons] at hl
    rw [List.sum_cons] at hs
    have hy : y ≤ 10 := by omega
    have ha := mem_wordsSum (d := 7) (s := 10 - y) (a := a) (by omega) (by omega)
    interval_cases y
    · exact good_of_coverAll certWords_good cov10_0_0 _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
    · exact good_of_coverAll certWords_good cov10_0_1 _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
    · exact good_of_coverAll certWords_good cov10_0_2 _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
    · exact good_of_coverAll certWords_good cov10_0_3 _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
    · exact good_of_coverAll certWords_good cov10_0_4 _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
    · exact good_of_coverAll certWords_good cov10_0_5 _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
    · exact good_of_coverAll certWords_good cov10_0_6 _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
    · exact good_of_coverAll certWords_good cov10_0_7 _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
    · exact good_of_coverAll certWords_good cov10_0_8 _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
    · exact good_of_coverAll certWords_good cov10_0_9 _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
    · exact good_of_coverAll certWords_good cov10_0_10 _ (List.mem_map.mpr ⟨a, ha, rfl⟩)

/-- Every word with nine entries, sum `10` and an entry `0` is good. -/
theorem good10 (a : List ℕ) (hl : a.length = 9) (hs : a.sum = 10) (h0 : 0 ∈ a) : Good 10 a :=
  good_of_zero (good10_0) hl hs h0

/-- The digits for the 165 words with positive entries and sum `12`. -/
def w12p : ℕ :=
  0xcaa8cad0caf0d010d050d048d008cae8cac8cac7cb06d030d070d0a7d067d027cb07cae6d025d084d0d0d0c6d086d031d005d064d0c3d0e2d0d2d071d044d0a3d0d5d0c8d0a8d054d074d088d068d013d033d028caf2cb08cad1caa7cad8caf8d018d058d047d007cae7cac6cb05d038d078d0a6d066d026cae5d024d083d0d8d0c5d085d004d063d0c2d0e1d0d1d043d0a2d0d4d0c7d053d073d087d012d032caf1caa6cad7caf7d017d057d046d006cac5cb04d037d077d0a5d065cae4d023d082d0d7d0c4d003d062d0c1d0e0d042d0a1d0d3d052d072d011caa5cad6caf6d016d056d045cac4cb03d036d076d0a4cae3d022d081d0d6d002d061d0c0d041d0a0d051caa4cad5caf5d015d055cac3cb02d035d075cae2d021d080d001d060d040caa3cad4caf4d014cac2cb01d034cae1d020d000caa2cad3caf3cac1cb00cae0caa1cad2cac0caa0

theorem cov12p : coverAll certWords ((wordsSum 9 3).map (List.map (fun x => x + 1))) w12p = true := by decide +kernel

/-- Every word with nine positive entries and sum `12` is good. -/
theorem good12p (a : List ℕ) (hl : a.length = 9) (hs : a.sum = 12) (h0 : 0 ∉ a) : Good 10 a :=
  good_of_coverAll certWords_good cov12p a (mem_wordsPos hl hs h0)

end SGCrit.D9
