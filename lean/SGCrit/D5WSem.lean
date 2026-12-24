import SGCrit.D5WGen
import SGCrit.FromBU
import SGCrit.Spec2

/-!
# The `d = 5` witness: from colourings to assignments

Let `V = {0, 4}` and `W = {2, 6}` (the note's `{1,5}` and `{3,7}`), vertices `2` and `14` of `SG(9,2)` in the
numbering of `SGCrit.D5WGen`. If no assignment satisfies `cnf`, then:

* every proper colouring of `SG(9,2) - VW` with `6` colours gives `V` and `W` different colours (`col_ne`): otherwise
  rename the colours so that the clique `V`, `{1,3}`, `{2,5}`, `{6,8}` of `SG(9,2) - VW` gets `0, 1, 2, 3`, and read
  off an assignment satisfying `cnf`;
* so every proper colouring of `SG(9,2) - VW` with at most `6` colours is a proper colouring of `SG(9,2)`, and
  `SG(9,2)` has one with `7` colours (`sg_colorable`): `SG(9,2) - VW` and `SG(9,2)` have proper colourings with the
  same numbers of colours (`colorable_of_del`); hence `χ(SG(9,2)) ≤ χ(SG(9,2) - VW)` and the edge `VW` is not critical
  (`not_critical_of_unsat`). No lower bound on `χ(SG(9,2))` is used.
-/

namespace SGCrit.D5W

open SGCrit.RUP

/-- The subset of `Fin 9` with mask `m`. -/
def fs (m : ℕ) : Finset (Fin 9) := Finset.univ.filter (fun i => m.testBit i.val)

theorem mem_fs {m : ℕ} {i : Fin 9} : i ∈ fs m ↔ m.testBit i.val = true := by
  simp [fs]

theorem vm_ok : ∀ v < 27, (fs (vm.getD v 0)).card = 2 ∧
    ∀ i ∈ fs (vm.getD v 0), cycSucc i ∉ fs (vm.getD v 0) := by
  decide +kernel

theorem vm_lt : ∀ v < 27, vm.getD v 0 < 2 ^ 9 := by
  decide +kernel

/-- The vertex of `SG(9,2)` with number `v < 27`. -/
def vt (v : ℕ) (hv : v < 27) : SGVert 9 2 := ⟨fs (vm.getD v 0), (vm_ok v hv).1, (vm_ok v hv).2⟩

/-- `V = {0, 4}`, vertex `2`. -/
abbrev V0 : SGVert 9 2 := vt 2 (by norm_num)

/-- `W = {2, 6}`, vertex `14`. -/
abbrev W0 : SGVert 9 2 := vt 14 (by norm_num)

theorem V0_val : V0.1 = {0, 4} := by
  decide +kernel

theorem W0_val : W0.1 = {2, 6} := by
  decide +kernel

theorem fs_inj {m m' : ℕ} (hm : m < 2 ^ 9) (hm' : m' < 2 ^ 9) (h : fs m = fs m') : m = m' := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 9
  · have h1 : (⟨j, hj⟩ : Fin 9) ∈ fs m ↔ (⟨j, hj⟩ : Fin 9) ∈ fs m' := by rw [h]
    rw [mem_fs, mem_fs] at h1
    exact Bool.eq_iff_iff.mpr h1
  · have h9 : 2 ^ 9 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

theorem disj_of_land {m m' : ℕ} (h : m &&& m' = 0) : Disjoint (fs m) (fs m') := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  rw [mem_fs] at h1 h2
  have h3 : (m &&& m').testBit i.val = true := by
    rw [Nat.testBit_and, h1, h2]
    rfl
  rw [h, Nat.zero_testBit] at h3
  exact Bool.false_ne_true h3

/-- The pairs accepted by `edgeOK` are edges of `SG(9,2) - VW`. -/
theorem adj_of_edgeOK {u w : ℕ} (hu : u < 27) (hw : w < 27) (h : edgeOK u w = true) :
    ((SG 9 2).deleteEdges {s(V0, W0)}).Adj (vt u hu) (vt w hw) := by
  obtain ⟨-, hland, hn1, hn2⟩ := of_decide_eq_true h
  have hdisj : Disjoint (vt u hu).1 (vt w hw).1 := disj_of_land hland
  rw [SimpleGraph.deleteEdges_adj]
  refine ⟨?_, ?_⟩
  · show vt u hu ≠ vt w hw ∧ Disjoint (vt u hu).1 (vt w hw).1
    refine ⟨fun heq => ?_, hdisj⟩
    rw [heq] at hdisj
    have h0 := (Finset.disjoint_self_iff_empty _).mp hdisj
    have hc := (vt w hw).2.1
    rw [h0] at hc
    simp at hc
  · rw [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hn1 ⟨(fs_inj (vm_lt u hu) (vm_lt 2 (by norm_num)) (congrArg Subtype.val h1)).trans (by decide),
        (fs_inj (vm_lt w hw) (vm_lt 14 (by norm_num)) (congrArg Subtype.val h2)).trans (by decide)⟩
    · exact hn2 ⟨(fs_inj (vm_lt u hu) (vm_lt 14 (by norm_num)) (congrArg Subtype.val h1)).trans (by decide),
        (fs_inj (vm_lt w hw) (vm_lt 2 (by norm_num)) (congrArg Subtype.val h2)).trans (by decide)⟩

/-- The colour of vertex `v` under `C` (for `v < 27`; `0` otherwise). -/
def colAt (C : SGVert 9 2 → Fin 6) (v : ℕ) : ℕ := if h : v < 27 then (C (vt v h)).val else 0

theorem colAt_eq (C : SGVert 9 2 → Fin 6) {v : ℕ} (hv : v < 27) : colAt C v = (C (vt v hv)).val :=
  dite_eq_left hv

theorem colAt_lt (C : SGVert 9 2 → Fin 6) (v : ℕ) : colAt C v < 6 := by
  unfold colAt
  split
  · exact (C _).isLt
  · norm_num

/-- The assignment of `C`: the variable `6v + c + 1` is true when vertex `v` has colour `c`. -/
def asg (C : SGVert 9 2 → Fin 6) (n : ℕ) : Bool := colAt C ((n - 1) / 6) == (n - 1) % 6

theorem litTrue_lit (C : SGVert 9 2 → Fin 6) (v c : ℕ) (hc : c < 6) :
    litTrue (asg C) (lit v c) = (colAt C v == c) := by
  have h1 : (6 * v + c + 1 - 1) / 6 = v := by omega
  have h2 : (6 * v + c + 1 - 1) % 6 = c := by omega
  have hpos : (0 : ℤ) < lit v c := by unfold lit; omega
  have habs : (lit v c).natAbs = 6 * v + c + 1 := Int.natAbs_natCast _
  unfold litTrue
  rw [ite_eq_left hpos, habs]
  unfold asg
  rw [h1, h2]

theorem litTrue_neg_lit (C : SGVert 9 2 → Fin 6) (v c : ℕ) (hc : c < 6) :
    litTrue (asg C) (-lit v c) = !(colAt C v == c) := by
  rw [litTrue_neg _ _ (by unfold lit; omega), litTrue_lit C v c hc]

theorem edge_true {x y c : ℕ} (h : x ≠ y) : (!(x == c) || !(y == c)) = true := by
  by_cases hx : x = c
  · subst hx
    simp [Ne.symm h]
  · simp [hx]

theorem unit_true (C : SGVert 9 2 → Fin 6) (v c : ℕ) (hv : v < 27) (hc : c < 6) (h : (C (vt v hv)).val = c) :
    clauseTrue (asg C) [lit v c] = true := by
  unfold clauseTrue
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  rw [litTrue_lit C v c hc, colAt_eq C hv, h]
  exact beq_self_eq_true c

/-- A proper colouring of `SG(9,2) - VW` with `6` colours satisfying the five colour constraints gives an assignment
satisfying `cnf`. -/
theorem cnf_sat (C : SGVert 9 2 → Fin 6)
    (hC : ∀ U U', ((SG 9 2).deleteEdges {s(V0, W0)}).Adj U U' → C U ≠ C U')
    (h2 : (C (vt 2 (by norm_num))).val = 0) (h14 : (C (vt 14 (by norm_num))).val = 0)
    (h6 : (C (vt 6 (by norm_num))).val = 1) (h13 : (C (vt 13 (by norm_num))).val = 2)
    (h26 : (C (vt 26 (by norm_num))).val = 3) :
    ∀ cl ∈ cnf, clauseTrue (asg C) cl = true := by
  intro cl hcl
  simp only [cnf, List.mem_append] at hcl
  rcases hcl with (hcl | hcl) | hcl
  · simp only [aloCl, List.mem_map, List.mem_range] at hcl
    obtain ⟨v, -, rfl⟩ := hcl
    unfold clauseTrue
    rw [List.any_eq_true]
    refine ⟨lit v (colAt C v), List.mem_map.mpr ⟨colAt C v, List.mem_range.mpr (colAt_lt C v), rfl⟩, ?_⟩
    rw [litTrue_lit C v _ (colAt_lt C v)]
    exact beq_self_eq_true _
  · simp only [edgeCl, List.mem_flatMap, List.mem_range] at hcl
    obtain ⟨u, hu, w, hw, hcl⟩ := hcl
    split at hcl
    · rename_i hok
      simp only [List.mem_map, List.mem_range] at hcl
      obtain ⟨c, hc, rfl⟩ := hcl
      have hne := hC _ _ (adj_of_edgeOK hu hw hok)
      unfold clauseTrue
      simp only [List.any_cons, List.any_nil, Bool.or_false]
      rw [litTrue_neg_lit C u c hc, litTrue_neg_lit C w c hc, colAt_eq C hu, colAt_eq C hw]
      exact edge_true (fun h => hne (Fin.ext h))
    · simp at hcl
  · simp only [unitCl, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl | rfl
    · exact unit_true C 2 0 (by norm_num) (by norm_num) h2
    · exact unit_true C 14 0 (by norm_num) (by norm_num) h14
    · exact unit_true C 6 1 (by norm_num) (by norm_num) h6
    · exact unit_true C 13 2 (by norm_num) (by norm_num) h13
    · exact unit_true C 26 3 (by norm_num) (by norm_num) h26

/-- A renaming of the colours: it sends `c0, c1, c2, c3` to `0, 1, 2, 3` when they are distinct (`ren_spec`). -/
def ren (c0 c1 c2 c3 : Fin 6) : Equiv.Perm (Fin 6) :=
  let p1 := Equiv.swap c0 0
  let p2 := Equiv.swap (p1 c1) 1 * p1
  let p3 := Equiv.swap (p2 c2) 2 * p2
  Equiv.swap (p3 c3) 3 * p3

theorem ren_spec : ∀ c0 c1 c2 c3 : Fin 6, c0 ≠ c1 → c0 ≠ c2 → c0 ≠ c3 → c1 ≠ c2 → c1 ≠ c3 → c2 ≠ c3 →
    ren c0 c1 c2 c3 c0 = 0 ∧ ren c0 c1 c2 c3 c1 = 1 ∧ ren c0 c1 c2 c3 c2 = 2 ∧ ren c0 c1 c2 c3 c3 = 3 := by
  decide +kernel

/-- If `cnf` is unsatisfiable, every proper colouring of `SG(9,2) - VW` with `6` colours gives `V` and `W` different
colours. -/
theorem col_ne (hu : ∀ a : ℕ → Bool, ¬ ∀ c ∈ cnf, clauseTrue a c = true) (C : SGVert 9 2 → Fin 6)
    (hC : ∀ U U', ((SG 9 2).deleteEdges {s(V0, W0)}).Adj U U' → C U ≠ C U') : C V0 ≠ C W0 := by
  intro heq
  have e : ∀ u w (hu : u < 27) (hw : w < 27), edgeOK u w = true → C (vt u hu) ≠ C (vt w hw) :=
    fun u w hu hw h => hC _ _ (adj_of_edgeOK hu hw h)
  have h01 := e 2 6 (by norm_num) (by norm_num) (by decide +kernel)
  have h02 := e 2 13 (by norm_num) (by norm_num) (by decide +kernel)
  have h03 := e 2 26 (by norm_num) (by norm_num) (by decide +kernel)
  have h12 := e 6 13 (by norm_num) (by norm_num) (by decide +kernel)
  have h13 := e 6 26 (by norm_num) (by norm_num) (by decide +kernel)
  have h23 := e 13 26 (by norm_num) (by norm_num) (by decide +kernel)
  obtain ⟨r0, r1, r2, r3⟩ := ren_spec _ _ _ _ h01 h02 h03 h12 h13 h23
  apply hu (asg (fun U => ren (C (vt 2 (by norm_num))) (C (vt 6 (by norm_num))) (C (vt 13 (by norm_num)))
    (C (vt 26 (by norm_num))) (C U)))
  apply cnf_sat
  · intro U U' hadj h
    exact hC U U' hadj ((Equiv.injective _) h)
  · rw [r0]
    rfl
  · have heq' : C (vt 14 (by norm_num)) = C (vt 2 (by norm_num)) := heq.symm
    rw [heq', r0]
    rfl
  · rw [r1]
    rfl
  · rw [r2]
    rfl
  · rw [r3]
    rfl

/-- If `cnf` is unsatisfiable and `SG(9,2) - VW` has a proper colouring with `m` colours, then so has `SG(9,2)`: for
`m ≤ 6` the colouring itself is one (`col_ne`), and for `m ≥ 7` there is one by `sg_colorable`. -/
theorem colorable_of_del (hu : ∀ a : ℕ → Bool, ¬ ∀ c ∈ cnf, clauseTrue a c = true) (m : ℕ)
    (h : ((SG 9 2).deleteEdges {s(V0, W0)}).Colorable m) : (SG 9 2).Colorable m := by
  by_cases hm : m ≤ 6
  · obtain ⟨C⟩ := h
    have hne : C V0 ≠ C W0 := by
      intro heq
      apply col_ne hu (fun U => Fin.castLE hm (C U))
        (fun U U' hadj h => C.valid hadj (Fin.ext (by simpa using congrArg Fin.val h)))
      show Fin.castLE hm (C V0) = Fin.castLE hm (C W0)
      rw [heq]
    refine ⟨SimpleGraph.Coloring.mk C ?_⟩
    intro U U' hadj
    by_cases he : s(U, U') = s(V0, W0)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne
      · exact fun h => hne h.symm
    · exact C.valid (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, by simpa using he⟩)
  · exact (sg_colorable 9 2 (by norm_num) (by norm_num)).mono (by omega)

/-- If `cnf` is unsatisfiable, the edge `VW` of `SG(9,2)` is not critical (no lower bound on `χ(SG(9,2))` is
used). -/
theorem not_critical_of_unsat (hu : ∀ a : ℕ → Bool, ¬ ∀ c ∈ cnf, clauseTrue a c = true) :
    ¬ IsCriticalEdge (SG 9 2) s(V0, W0) := by
  unfold IsCriticalEdge
  exact not_lt.mpr (SimpleGraph.chromaticNumber_le_of_forall_imp (colorable_of_del hu))

theorem V0W0_adj : (SG 9 2).Adj V0 W0 := by
  refine ⟨fun h => ?_, ?_⟩
  · have h1 := congrArg Subtype.val h
    rw [V0_val, W0_val] at h1
    exact absurd h1 (by decide +kernel)
  · rw [V0_val, W0_val]
    decide +kernel

theorem V0W0_interlacing : Interlacing V0.1 W0.1 := by
  rw [V0_val, W0_val]
  constructor
  · intro x hx x' hx' hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
    rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl
    · exact absurd rfl hne
    · exact ⟨2, by simp, by decide, by decide⟩
    · exact ⟨6, by simp, by decide, by decide⟩
    · exact absurd rfl hne
  · intro y hy y' hy' hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy hy'
    rcases hy with rfl | rfl <;> rcases hy' with rfl | rfl
    · exact absurd rfl hne
    · exact ⟨4, by simp, by decide, by decide⟩
    · exact ⟨0, by simp, by decide, by decide⟩
    · exact absurd rfl hne

end SGCrit.D5W
