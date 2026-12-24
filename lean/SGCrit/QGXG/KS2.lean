import SGCrit.QGXG.L4a
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.List.Zip

/-!
# The almost-interlacing pairs of Kaiser and Stehlík [KS2]

[KS2] is T. Kaiser and M. Stehlík, *Edge-critical subgraphs of Schrijver graphs II: The general case*, J. Combin.
Theory Ser. B 152 (2022), 453–482; definitions and numbering as in arXiv:2007.09204v1, Sections 2 and 3. This file
states the definitions of [KS2] as they are written there and proves that they give the almost-interlacing pairs of
Section 9 of the note (`KS2.almostInter_iff`).

* `KS2.cIcc n a b`: the interval `[a, b] = {a, a + 1, …, b}` of `C_n`, through `n` and `1` when `a > b`.
* `KS2.Admissible n A B d c`: the interval `[d, c]` is `AB`-admissible: `|[d,c] ∩ A| = |[d,c] ∩ B| = c` and
  `c, d ∉ A ∪ B`.
* `KS2.switch n d c (A, B) = (A ∆ ([d,c] ∩ (A ∪ B)), B ∆ ([d,c] ∩ (A ∪ B)))`, switching at `[d, c]`;
  `KS2.switchAlong n L` switches at the intervals `[d_1, c_1], [d_2, c_2], …` of the list `L = [(d_1, c_1), …]`, in
  this order.
* `KS2.Interlacing A B`: `A` and `B` alternate on `[n]`, that is, following `C_n` from `1` to `n`, any two
  consecutive elements of `A ∪ B` lie in different sets.
* `KS2.AlmostInter n k A B`: `A` and `B` are disjoint vertices of `SG(n,k)` and there are `C = [c_1, …, c_m]` and
  `D = [d_1, …, d_m]` with (1) `1 ≤ c_1 < ⋯ < c_m ≤ k - 1`, (2) `k + 1 ≤ d_m < ⋯ < d_1 ≤ n`, (3) every interval
  `[d_i, c_i]` is `AB`-admissible and (4) switching along the sequence `([d_i, c_i])_{i ∈ [m]}` changes `AB` to an
  interlacing pair. (The set `X = C ∪ D` of [KS2] is the set of the entries of the two lists.)

The differences from the formalization of Section 9 in `SGCrit/QGXG/Basic.lean` are only of form: it lists the pairs
`(c_i, d_i)`; it writes `[d_i, c_i]` as `[d_i, n] ∪ [1, c_i]` (`inDC`) and (C1) as `c_i + 1 ≤ k`; it describes the
switched pair through the parity of the number of intervals that contain an element (`SwIn`); and it reads
interlacing cyclically, as the note does (`AltOK`: also the last and the first element of `A ∪ B` lie in different
sets). Linear alternation implies the cyclic one because `|A ∪ B| = 2k` is even (`const_of_lin`, `altOK_iff_F`).
-/

namespace SGCrit.QGXG

/-- Linear alternation suffices: if any two elements `x < y` of `S = A ∪ B` with no element of `S` between them switch
to different sets, then the invariant `F` has constant parity on `S`. (With `altOK_iff_F`, the switched pair then
interlaces cyclically.) -/
theorem const_of_lin {A B : Finset ℕ} {P : List (ℕ × ℕ)} (hP : ∀ p ∈ P, p.1 < p.2)
    (hlin : ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, x < y → (∀ s ∈ A ∪ B, ¬ (x < s ∧ s < y)) →
      (SwIn P A x ↔ ¬ SwIn P A y)) :
    ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, F A B P x % 2 = F A B P y % 2 := by
  have hF : ∀ z, F A B P z = ind A z + cnt P z + rk (A ∪ B) z := by
    intro z
    unfold F
    rw [cnt_eq hP]
    omega
  have step : ∀ x y, y ∈ A ∪ B → x < y → (∀ s ∈ A ∪ B, ¬ (x < s ∧ s < y)) →
      (SwIn P A x ↔ ¬ SwIn P A y) → F A B P x % 2 = F A B P y % 2 := by
    intro x y hy hlt hno h
    have hr := rk_gap_lt hy hlt hno
    rw [swIn_iff, swIn_iff] at h
    rw [hF x, hF y, hr]
    by_cases h1 : (ind A x + cnt P x) % 2 = 1
    · have h2 := h.mp h1
      omega
    · have h2 : (ind A y + cnt P y) % 2 = 1 := by
        by_contra h2
        exact h1 (h.mpr h2)
      omega
  rcases (A ∪ B).eq_empty_or_nonempty with he | hne
  · intro x hx
    rw [he] at hx
    exact absurd hx (Finset.notMem_empty x)
  · set m := (A ∪ B).min' hne with hm_def
    have hm : m ∈ A ∪ B := Finset.min'_mem _ hne
    have hmin : ∀ s ∈ A ∪ B, m ≤ s := fun s hs => Finset.min'_le _ s hs
    have key : ∀ z, z ∈ A ∪ B → F A B P z % 2 = F A B P m % 2 := by
      intro z
      induction z using Nat.strong_induction_on with
      | _ z ih =>
        intro hz
        by_cases hzm : z = m
        · rw [hzm]
        · have hlt : m < z := lt_of_le_of_ne (hmin z hz) (Ne.symm hzm)
          have hT : ((A ∪ B).filter (fun s => s < z)).Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hm, hlt⟩⟩
          set x := ((A ∪ B).filter (fun s => s < z)).max' hT with hx_def
          have hxT : x ∈ (A ∪ B).filter (fun s => s < z) := Finset.max'_mem _ hT
          rw [Finset.mem_filter] at hxT
          have hno : ∀ s ∈ A ∪ B, ¬ (x < s ∧ s < z) := by
            intro s hs hxs
            have hsT : s ∈ (A ∪ B).filter (fun s => s < z) := Finset.mem_filter.mpr ⟨hs, hxs.2⟩
            have hsx : s ≤ x := Finset.le_max' _ s hsT
            omega
          rw [← step x z hz hxT.2 hno (hlin x hxT.1 z hz hxT.2 hno)]
          exact ih x hxT.2 hxT.1
    intro x hx y hy
    rw [key x hx, key y hy]

namespace KS2

/-- The interval `[a, b] = {a, a + 1, …, b}` of `C_n` ([KS2, Section 2]); through `n` and `1` when `a > b` (all of
`[n]` when `b = a - 1`). -/
def cIcc (n a b : ℕ) : Finset ℕ := if a ≤ b then Finset.Icc a b else Finset.Icc a n ∪ Finset.Icc 1 b

/-- `[d, c]` is `AB`-admissible ([KS2, Section 2]): `|[d,c] ∩ A| = |[d,c] ∩ B| = c` and `c, d ∉ A ∪ B`. -/
def Admissible (n : ℕ) (A B : Finset ℕ) (d c : ℕ) : Prop :=
  (cIcc n d c ∩ A).card = c ∧ (cIcc n d c ∩ B).card = c ∧ c ∉ A ∪ B ∧ d ∉ A ∪ B

/-- Switching at `[d, c]` ([KS2, Section 2]): `(A, B) ↦ (A ∆ [d,c]_{A∪B}, B ∆ [d,c]_{A∪B})`. -/
def switch (n d c : ℕ) (AB : Finset ℕ × Finset ℕ) : Finset ℕ × Finset ℕ :=
  (symmDiff AB.1 (cIcc n d c ∩ (AB.1 ∪ AB.2)), symmDiff AB.2 (cIcc n d c ∩ (AB.1 ∪ AB.2)))

/-- Switching along the sequence of intervals `[d_1, c_1], [d_2, c_2], …` given by `L = [(d_1, c_1), (d_2, c_2), …]`,
in this order ([KS2, Section 2]). -/
def switchAlong (n : ℕ) (L : List (ℕ × ℕ)) (AB : Finset ℕ × Finset ℕ) : Finset ℕ × Finset ℕ :=
  L.foldl (fun p q => switch n q.1 q.2 p) AB

/-- `A` and `B` alternate on `[n]` (form an interlacing pair, [KS2, Section 2]; for disjoint `A`, `B`, as in [KS2]):
following `C_n` from `1` to `n`, any two consecutive elements `x < y` of `A ∪ B` lie in different sets. -/
def Interlacing (A B : Finset ℕ) : Prop :=
  ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, x < y → (∀ s ∈ A ∪ B, ¬ (x < s ∧ s < y)) → (x ∈ A ↔ y ∈ B)

/-- `(A, B)` is almost-interlacing ([KS2, Section 3]): `A` and `B` are disjoint vertices of `SG(n,k)`, and there are
`C = [c_1, …, c_m]` and `D = [d_1, …, d_m]` with `1 ≤ c_1 < ⋯ < c_m ≤ k - 1`, `k + 1 ≤ d_m < ⋯ < d_1 ≤ n`, every
interval `[d_i, c_i]` `AB`-admissible, such that switching along `([d_i, c_i])_{i ∈ [m]}` gives an interlacing pair. -/
def AlmostInter (n k : ℕ) (A B : Finset ℕ) : Prop :=
  IsV n k A ∧ IsV n k B ∧ Disjoint A B ∧
    ∃ C D : List ℕ, C.length = D.length ∧
      C.Pairwise (· < ·) ∧ (∀ c ∈ C, 1 ≤ c ∧ c ≤ k - 1) ∧
      D.Pairwise (· > ·) ∧ (∀ d ∈ D, k + 1 ≤ d ∧ d ≤ n) ∧
      (∀ q ∈ D.zip C, Admissible n A B q.1 q.2) ∧
      Interlacing (switchAlong n (D.zip C) (A, B)).1 (switchAlong n (D.zip C) (A, B)).2

theorem mem_cIcc_of_lt {n c d z : ℕ} (hcd : c < d) (hz1 : 1 ≤ z) (hzn : z ≤ n) :
    z ∈ cIcc n d c ↔ inDC c d z := by
  unfold cIcc inDC
  split_ifs with h
  · exact absurd h (by omega)
  · rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
    constructor
    · intro h'
      omega
    · intro h'
      omega

/-- For a set `X ⊆ [n]` and `c < d`, the elements of `X` in `[d, n] ∪ [1, c]` are those in the interval `[d, c]`. -/
theorem filter_inDC {n c d : ℕ} (hcd : c < d) {X : Finset ℕ} (hX : ∀ z ∈ X, 1 ≤ z ∧ z ≤ n) :
    X.filter (fun z => inDC c d z) = cIcc n d c ∩ X := by
  ext z
  rw [Finset.mem_filter, Finset.mem_inter]
  constructor
  · rintro ⟨hz, h⟩
    exact ⟨(mem_cIcc_of_lt hcd (hX z hz).1 (hX z hz).2).mpr h, hz⟩
  · rintro ⟨h, hz⟩
    exact ⟨hz, (mem_cIcc_of_lt hcd (hX z hz).1 (hX z hz).2).mp h⟩

/-- Switching at one interval keeps `A ∪ B` and disjointness, and moves exactly the elements of the interval. -/
theorem switch_spec {n d c : ℕ} {A1 B1 : Finset ℕ} (hd : Disjoint A1 B1) :
    (switch n d c (A1, B1)).1 ∪ (switch n d c (A1, B1)).2 = A1 ∪ B1 ∧
    Disjoint (switch n d c (A1, B1)).1 (switch n d c (A1, B1)).2 ∧
    ∀ z ∈ A1 ∪ B1, (z ∈ (switch n d c (A1, B1)).1 ↔ (z ∈ A1 ↔ z ∉ cIcc n d c)) := by
  have hdz : ∀ z, z ∈ A1 → z ∉ B1 := fun z hz hz' => Finset.disjoint_left.mp hd hz hz'
  simp only [switch]
  refine ⟨?_, ?_, ?_⟩
  · ext z
    have := hdz z
    simp only [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_inter]
    by_cases h1 : z ∈ A1 <;> by_cases h2 : z ∈ B1 <;> by_cases h3 : z ∈ cIcc n d c <;> simp_all
  · rw [Finset.disjoint_left]
    intro z
    have := hdz z
    simp only [Finset.mem_symmDiff, Finset.mem_inter, Finset.mem_union]
    by_cases h1 : z ∈ A1 <;> by_cases h2 : z ∈ B1 <;> by_cases h3 : z ∈ cIcc n d c <;> simp_all
  · intro z hz
    have := hdz z
    rw [Finset.mem_union] at hz
    simp only [Finset.mem_symmDiff, Finset.mem_inter, Finset.mem_union]
    by_cases h1 : z ∈ A1 <;> by_cases h2 : z ∈ B1 <;> by_cases h3 : z ∈ cIcc n d c <;> simp_all

/-- The number of intervals `[d_i, c_i]` of `L = [(d_1, c_1), …]` that contain `z`. -/
def num (n : ℕ) (L : List (ℕ × ℕ)) (z : ℕ) : ℕ := L.countP (fun q => decide (z ∈ cIcc n q.1 q.2))

/-- Switching along a sequence keeps `A ∪ B` and disjointness; an element ends in the first set exactly when it
started there and lies in an even number of the intervals, or started in the second set and lies in an odd number. -/
theorem switchAlong_spec (n : ℕ) (L : List (ℕ × ℕ)) : ∀ (A1 B1 : Finset ℕ), Disjoint A1 B1 →
    (switchAlong n L (A1, B1)).1 ∪ (switchAlong n L (A1, B1)).2 = A1 ∪ B1 ∧
    Disjoint (switchAlong n L (A1, B1)).1 (switchAlong n L (A1, B1)).2 ∧
    ∀ z ∈ A1 ∪ B1, (z ∈ (switchAlong n L (A1, B1)).1 ↔ (z ∈ A1 ↔ num n L z % 2 = 0)) := by
  induction L with
  | nil =>
    intro A1 B1 hd
    refine ⟨rfl, hd, fun z _ => ?_⟩
    simp [switchAlong, num]
  | cons q L ih =>
    intro A1 B1 hd
    obtain ⟨hu, hdj, hm⟩ := switch_spec (n := n) (d := q.1) (c := q.2) hd
    obtain ⟨hu', hdj', hm'⟩ := ih _ _ hdj
    have hfold : switchAlong n (q :: L) (A1, B1) =
        switchAlong n L ((switch n q.1 q.2 (A1, B1)).1, (switch n q.1 q.2 (A1, B1)).2) := rfl
    rw [hfold]
    refine ⟨hu'.trans hu, hdj', fun z hz => ?_⟩
    have hz' : z ∈ (switch n q.1 q.2 (A1, B1)).1 ∪ (switch n q.1 q.2 (A1, B1)).2 := hu ▸ hz
    rw [hm' z hz', hm z hz]
    simp only [num, List.countP_cons, decide_eq_true_eq]
    rcases Nat.mod_two_eq_zero_or_one (L.countP (fun q => decide (z ∈ cIcc n q.1 q.2))) with hN | hN <;>
      by_cases ha : z ∈ A1 <;> by_cases h : z ∈ cIcc n q.1 q.2 <;> simp [ha, h] <;> omega

theorem num_swap {n : ℕ} {P : List (ℕ × ℕ)} (hP : ∀ p ∈ P, p.1 < p.2) {z : ℕ} (hz1 : 1 ≤ z) (hzn : z ≤ n) :
    num n (P.map Prod.swap) z = cnt P z := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    have hp : p.1 < p.2 := hP p (List.mem_cons.mpr (Or.inl rfl))
    have ih' := ih (fun q hq => hP q (List.mem_cons.mpr (Or.inr hq)))
    have hmem := mem_cIcc_of_lt (n := n) hp hz1 hzn
    simp only [num, cnt, List.map_cons, List.countP_cons, decide_eq_true_eq, Prod.fst_swap,
      Prod.snd_swap] at ih' ⊢
    rw [ih']
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hmem.mp h1) h2
    · exact absurd (hmem.mpr h2) h1
    · rfl

/-- After switching `(A, B)` along the intervals of a control system, the elements of `A ∪ B` in the first set are
those with `SwIn`. -/
theorem switched_mem {n k : ℕ} {A B : Finset ℕ} {P : List (ℕ × ℕ)} (hp : IsPair n k A B) (hcs : CS n k A B P) :
    (switchAlong n (P.map Prod.swap) (A, B)).1 ∪ (switchAlong n (P.map Prod.swap) (A, B)).2 = A ∪ B ∧
    Disjoint (switchAlong n (P.map Prod.swap) (A, B)).1 (switchAlong n (P.map Prod.swap) (A, B)).2 ∧
    ∀ z ∈ A ∪ B, (z ∈ (switchAlong n (P.map Prod.swap) (A, B)).1 ↔ SwIn P A z) := by
  obtain ⟨hu, hdj, hm⟩ := switchAlong_spec n (P.map Prod.swap) A B hp.2.2
  refine ⟨hu, hdj, fun z hz => ?_⟩
  have hz1n : 1 ≤ z ∧ z ≤ n := by
    rcases Finset.mem_union.mp hz with h | h
    · exact hp.1.1 z h
    · exact hp.2.1.1 z h
  rw [hm z hz, num_swap hcs.lt hz1n.1 hz1n.2]
  rfl

/-- For a control system, interlacing of the switched pair in the sense of [KS2] (linear) is the cyclic condition
`AltOK` of Section 9. -/
theorem interlacing_iff {n k : ℕ} {A B : Finset ℕ} {P : List (ℕ × ℕ)} (hp : IsPair n k A B) (hcs : CS n k A B P) :
    Interlacing (switchAlong n (P.map Prod.swap) (A, B)).1 (switchAlong n (P.map Prod.swap) (A, B)).2 ↔
      AltOK A B P := by
  obtain ⟨hu, hdj, hm⟩ := switched_mem hp hcs
  set A' := (switchAlong n (P.map Prod.swap) (A, B)).1 with hA'
  set B' := (switchAlong n (P.map Prod.swap) (A, B)).2 with hB'
  have hB'mem : ∀ y ∈ A ∪ B, (y ∈ B' ↔ ¬ SwIn P A y) := by
    intro y hy
    rw [← hm y hy]
    have hy' : y ∈ A' ∪ B' := hu ▸ hy
    constructor
    · intro hb ha
      exact Finset.disjoint_left.mp hdj ha hb
    · intro ha
      rcases Finset.mem_union.mp hy' with h | h
      · exact absurd h ha
      · exact h
  unfold Interlacing
  rw [hu]
  constructor
  · intro h
    apply (altOK_iff_F hp hcs).mpr
    apply const_of_lin hcs.lt
    intro x hx y hy hlt hno
    have := h x hx y hy hlt hno
    rw [hm x hx, hB'mem y hy] at this
    exact this
  · intro halt x hx y hy hlt hno
    rw [hm x hx, hB'mem y hy]
    exact halt x y ⟨hx, hy, Or.inl ⟨hlt, hno⟩⟩

/-- **The almost-interlacing pairs of [KS2] are those of Section 9 of the note.** -/
theorem almostInter_iff {n k : ℕ} {A B : Finset ℕ} : AlmostInter n k A B ↔ QGXG.AlmostInter n k A B := by
  constructor
  · rintro ⟨hA, hB, hdis, C, D, hlen, hC, hCm, hD, hDm, hadm, hint⟩
    have hp : IsPair n k A B := ⟨hA, hB, hdis⟩
    set P := C.zip D with hP
    have hfst : P.map Prod.fst = C := List.map_fst_zip (le_of_eq hlen)
    have hsnd : P.map Prod.snd = D := List.map_snd_zip (le_of_eq hlen.symm)
    have hsw : P.map Prod.swap = D.zip C := List.zip_swap C D
    have hmemP : ∀ p ∈ P, p.1 ∈ C ∧ p.2 ∈ D := fun p hp' => List.of_mem_zip hp'
    have hadmP : ∀ p ∈ P, Admissible n A B p.2 p.1 := by
      intro p hp'
      have : Prod.swap p ∈ D.zip C := hsw ▸ List.mem_map_of_mem hp'
      exact hadm _ this
    have hlt : ∀ p ∈ P, p.1 < p.2 := by
      intro p hp'
      have h1 := hCm _ (hmemP p hp').1
      have h2 := hDm _ (hmemP p hp').2
      omega
    have hfilt : ∀ p ∈ P, ∀ X : Finset ℕ, (∀ z ∈ X, 1 ≤ z ∧ z ≤ n) →
        X.filter (fun z => inDC p.1 p.2 z) = cIcc n p.2 p.1 ∩ X :=
      fun p hp' _ hX => filter_inDC (hlt p hp') hX
    have hcs : CS n k A B P := by
      refine ⟨by rw [hfst]; exact hC, by rw [hsnd]; exact hD, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp'
        have := hCm _ (hmemP p hp').1
        omega
      · intro p hp'
        exact hDm _ (hmemP p hp').2
      · intro p hp'
        obtain ⟨-, -, h1, h2⟩ := hadmP p hp'
        rw [Finset.mem_union, not_or] at h1 h2
        exact ⟨h1.1, h1.2, h2.1, h2.2⟩
      · intro p hp'
        rw [hfilt p hp' A hA.1]
        exact (hadmP p hp').1
      · intro p hp'
        rw [hfilt p hp' B hB.1]
        exact (hadmP p hp').2.1
    refine ⟨hp, P, hcs, ?_⟩
    rw [← hsw] at hint
    exact (interlacing_iff hp hcs).mp hint
  · rintro ⟨hp, P, hcs, halt⟩
    have hsw : (P.map Prod.snd).zip (P.map Prod.fst) = P.map Prod.swap := by
      rw [List.zip_map']
      rfl
    have hfilt : ∀ p ∈ P, ∀ X : Finset ℕ, (∀ z ∈ X, 1 ≤ z ∧ z ≤ n) →
        X.filter (fun z => inDC p.1 p.2 z) = cIcc n p.2 p.1 ∩ X :=
      fun p hp' _ hX => filter_inDC (hcs.lt p hp') hX
    refine ⟨hp.1, hp.2.1, hp.2.2, P.map Prod.fst, P.map Prod.snd, by simp, hcs.c_lt, ?_, hcs.d_gt, ?_, ?_, ?_⟩
    · intro c hc
      obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hc
      have := hcs.c_mem p hp'
      omega
    · intro d hd
      obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hd
      exact hcs.d_mem p hp'
    · intro q hq
      rw [hsw] at hq
      obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hq
      obtain ⟨h1, h2, h3, h4⟩ := hcs.notin p hp'
      refine ⟨?_, ?_, ?_, ?_⟩
      · show (cIcc n p.2 p.1 ∩ A).card = p.1
        rw [← hfilt p hp' A hp.1.1]
        exact hcs.cntA p hp'
      · show (cIcc n p.2 p.1 ∩ B).card = p.1
        rw [← hfilt p hp' B hp.2.1.1]
        exact hcs.cntB p hp'
      · show p.1 ∉ A ∪ B
        rw [Finset.mem_union, not_or]
        exact ⟨h1, h2⟩
      · show p.2 ∉ A ∪ B
        rw [Finset.mem_union, not_or]
        exact ⟨h3, h4⟩
    · rw [hsw]
      exact (interlacing_iff hp hcs).mpr halt

end KS2

end SGCrit.QGXG
