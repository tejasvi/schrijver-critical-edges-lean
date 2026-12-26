import SGCrit.QGXG.Low.Sign

/-!
# Tucker's lemma for sign vectors

A sign vector on the coordinates `1, …, m` is given by the disjoint sets of its positive and of its negative coordinates
(`Vec`); `X ≤ Y` means that `Y` arises from `X` by replacing zeros by signs, and `X.swap` is `-X`.

`tucker`: give every nonzero sign vector `X` on `n` coordinates a sign `s X` and a number `κ X < N`, such that `-X` has the
opposite sign and the same number, and such that comparable vectors with the same number have the same sign. Then `n ≤ N`.
This is Tucker's combinatorial lemma, with the labels `± (κ X + 1)`, for the barycentric subdivision of the boundary of the
cross-polytope (A. W. Tucker 1946; see J. Matoušek, Combinatorica 24 (2004) 163–170, and G. M. Ziegler, Invent. Math. 147 (2002)
671–691). `tucker_int` states it with integer labels, as in the first statement of Lemma 10.4 of version 7 of the note.

The proof is the counting argument of Ky Fan (Ann. of Math. 56 (1952) 431–437), with the functions on lists of
`SGCrit.QGXG.Low.Cochain` and the sign count of `SGCrit.QGXG.Low.Sign`. `ZT m F` is the sum of `F` over all maximal chains
`X_1 < ⋯ < X_m` of nonzero sign vectors on `m` coordinates. The chains on `m + 1` coordinates in which the coordinate `m + 1` has the
sign `+` arise from those on `m` coordinates by the prism of the map "add `+` at `m + 1`" and by a cone (`HT`); modulo 2 their
boundary is the sum over the chains on `m` coordinates (`HT_bd`). The other chains arise from these by changing all signs. (This
description of `ZT` explains the definition; it is not needed in the proof, which uses only `ZT_add`, `ZT_zero`, `ZT_dl` and `HT_bd`.)
The number of the maximal chains that the sign count counts is odd (`ZT_sg`), so there is one (`exists_counted`).
-/

namespace SGCrit.Ordered

open SGCrit.QGXG.Low

/-- A sign vector: the set of its positive and the set of its negative coordinates. -/
abbrev SV : Type := Finset ℕ × Finset ℕ

/-- `X` is a nonzero sign vector on the coordinates `1, …, m`. -/
def Vec (m : ℕ) (X : SV) : Prop :=
  Disjoint X.1 X.2 ∧ (∃ x, x ∈ X.1 ∨ x ∈ X.2) ∧ ∀ x, x ∈ X.1 ∨ x ∈ X.2 → 1 ≤ x ∧ x ≤ m

/-- `X` with the sign `+` at the coordinate `m`. -/
def ad (m : ℕ) (X : SV) : SV := (insert m X.1, X.2)

/-- The sign vector with the only nonzero coordinate `m`, with sign `+`. -/
def un (m : ℕ) : SV := ({m}, ∅)

theorem Vec.swap {m : ℕ} {X : SV} (h : Vec m X) : Vec m X.swap := by
  obtain ⟨h1, ⟨x, hx⟩, h3⟩ := h
  exact ⟨h1.symm, ⟨x, hx.symm⟩, fun y hy => h3 y hy.symm⟩

theorem Vec.succ {m : ℕ} {X : SV} (h : Vec m X) : Vec (m + 1) X :=
  ⟨h.1, h.2.1, fun x hx => ⟨(h.2.2 x hx).1, (h.2.2 x hx).2.trans (Nat.le_succ m)⟩⟩

theorem Vec.mono {m n : ℕ} {X : SV} (h : Vec m X) (hmn : m ≤ n) : Vec n X :=
  ⟨h.1, h.2.1, fun x hx => ⟨(h.2.2 x hx).1, (h.2.2 x hx).2.trans hmn⟩⟩

theorem Vec.ad {m : ℕ} {X : SV} (h : Vec m X) : Vec (m + 1) (ad (m + 1) X) := by
  refine ⟨?_, ⟨m + 1, Or.inl (Finset.mem_insert_self _ _)⟩, ?_⟩
  · show Disjoint (insert (m + 1) X.1) X.2
    rw [Finset.disjoint_insert_left]
    refine ⟨fun h1 => ?_, h.1⟩
    have := (h.2.2 _ (Or.inr h1)).2
    omega
  · rintro x (hx | hx)
    · rcases Finset.mem_insert.mp hx with h1 | h1
      · omega
      · have := h.2.2 x (Or.inl h1)
        omega
    · have := h.2.2 x (Or.inr hx)
      omega

theorem vec_un (m : ℕ) : Vec (m + 1) (un (m + 1)) := by
  refine ⟨Finset.disjoint_empty_right _, ⟨m + 1, Or.inl (Finset.mem_singleton_self _)⟩, ?_⟩
  rintro x (hx | hx)
  · have := Finset.mem_singleton.mp hx
    omega
  · exact absurd hx (Finset.notMem_empty x)

theorem le_ad (m : ℕ) (X : SV) : X ≤ ad m X := ⟨Finset.subset_insert _ _, le_rfl⟩

theorem ad_le_ad (m : ℕ) {X Y : SV} (h : X ≤ Y) : ad m X ≤ ad m Y := ⟨Finset.insert_subset_insert _ h.1, h.2⟩

theorem un_le_ad (m : ℕ) (X : SV) : un m ≤ ad m X :=
  ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _), Finset.empty_subset _⟩

theorem map_swap_swap (l : List SV) : (l.map Prod.swap).map Prod.swap = l := by
  rw [List.map_map, Prod.swap_swap_eq, List.map_id]

/-! ### The sums over the maximal chains -/

/-- The sum over the chains on `m + 1` coordinates in which the coordinate `m + 1` has the sign `+`, from the sum `z` over the
chains on `m` coordinates. -/
def HT (m : ℕ) (z : (List SV → ZMod 2) → ZMod 2) (F : List SV → ZMod 2) : ZMod 2 :=
  z (fun l => pl (ad (m + 1)) l F) + z (fun l => F (un (m + 1) :: l.map (ad (m + 1))))

/-- The sum of `F` over the maximal chains of nonzero sign vectors on `m` coordinates. -/
def ZT : ℕ → (List SV → ZMod 2) → ZMod 2
  | 0, F => F []
  | m + 1, F => HT m (ZT m) F + HT m (ZT m) (fun l => F (l.map Prod.swap))

theorem HT_add {m : ℕ} {z : (List SV → ZMod 2) → ZMod 2} (hz : ∀ F G, z (fun l => F l + G l) = z F + z G)
    (F G : List SV → ZMod 2) : HT m z (fun l => F l + G l) = HT m z F + HT m z G := by
  have e : (fun l => pl (ad (m + 1)) l (fun t => F t + G t)) = fun l => pl (ad (m + 1)) l F + pl (ad (m + 1)) l G :=
    funext fun l => pl_add _ l F G
  show z (fun l => pl (ad (m + 1)) l (fun t => F t + G t)) +
    z (fun l => F (un (m + 1) :: l.map (ad (m + 1))) + G (un (m + 1) :: l.map (ad (m + 1)))) = _
  rw [e, hz (fun l => pl (ad (m + 1)) l F) (fun l => pl (ad (m + 1)) l G),
    hz (fun l => F (un (m + 1) :: l.map (ad (m + 1)))) (fun l => G (un (m + 1) :: l.map (ad (m + 1))))]
  exact add_add_add_comm _ _ _ _

theorem ZT_add (m : ℕ) (F G : List SV → ZMod 2) : ZT m (fun l => F l + G l) = ZT m F + ZT m G := by
  induction m generalizing F G with
  | zero => rfl
  | succ m ih =>
    show HT m (ZT m) (fun l => F l + G l) + HT m (ZT m) (fun l => F (l.map Prod.swap) + G (l.map Prod.swap)) = _
    rw [HT_add ih F G, HT_add ih (fun l => F (l.map Prod.swap)) (fun l => G (l.map Prod.swap))]
    exact add_add_add_comm _ _ _ _

theorem ZT_swap (m : ℕ) (F : List SV → ZMod 2) : ZT m (fun l => F (l.map Prod.swap)) = ZT m F := by
  cases m with
  | zero => rfl
  | succ m =>
    show HT m (ZT m) (fun l => F (l.map Prod.swap)) + HT m (ZT m) (fun l => F ((l.map Prod.swap).map Prod.swap)) =
      HT m (ZT m) F + HT m (ZT m) (fun l => F (l.map Prod.swap))
    have e : (fun l : List SV => F ((l.map Prod.swap).map Prod.swap)) = F := funext fun l => by rw [map_swap_swap]
    rw [e]
    exact add_comm _ _

/-- The boundary of the sum over the chains with `+` at the last coordinate. -/
theorem HT_bd {m : ℕ} {z : (List SV → ZMod 2) → ZMod 2} (hz : ∀ F G, z (fun l => F l + G l) = z F + z G)
    (h0 : ∀ G, z (fun l => dl l G) = 0) (F : List SV → ZMod 2) : HT m z (fun l => dl l F) = z F := by
  have e1 : (fun l => pl (ad (m + 1)) l (fun t => dl t F)) =
      fun l => dl l (fun t => pl (ad (m + 1)) t F) + (F l + F (l.map (ad (m + 1)))) := by
    funext l
    have h := pl_homotopy (ad (m + 1)) l F
    linear_combination h - dl l (fun t => pl (ad (m + 1)) t F) * two_z
  have e2 : (fun l : List SV => dl (un (m + 1) :: l.map (ad (m + 1))) F) =
      fun l => F (l.map (ad (m + 1))) + dl l (fun t => F (un (m + 1) :: t.map (ad (m + 1)))) := by
    funext l
    show F (l.map (ad (m + 1))) + dl (l.map (ad (m + 1))) (fun t => F (un (m + 1) :: t)) = _
    rw [dl_map]
  show z (fun l => pl (ad (m + 1)) l (fun t => dl t F)) + z (fun l => dl (un (m + 1) :: l.map (ad (m + 1))) F) = z F
  rw [e1, e2, hz (fun l => dl l (fun t => pl (ad (m + 1)) t F)) (fun l => F l + F (l.map (ad (m + 1)))),
    hz F (fun l => F (l.map (ad (m + 1)))),
    hz (fun l => F (l.map (ad (m + 1)))) (fun l => dl l (fun t => F (un (m + 1) :: t.map (ad (m + 1))))), h0, h0]
  linear_combination z (fun l => F (l.map (ad (m + 1)))) * two_z

theorem ZT_dl (m : ℕ) (G : List SV → ZMod 2) : ZT m (fun l => dl l G) = 0 := by
  induction m generalizing G with
  | zero => rfl
  | succ m ih =>
    have e : (fun l : List SV => dl (l.map Prod.swap) G) = fun l => dl l (fun t => G (t.map Prod.swap)) :=
      funext fun l => dl_map Prod.swap l G
    show HT m (ZT m) (fun l => dl l G) + HT m (ZT m) (fun l => dl (l.map Prod.swap) G) = 0
    rw [e, HT_bd (ZT_add m) ih G, HT_bd (ZT_add m) ih (fun t => G (t.map Prod.swap)), ZT_swap, z2]

/-! ### The lists that occur are increasing -/

/-- The property of the lists that occur in `ZT m`: `m` nonzero sign vectors on `m` coordinates, in increasing order. -/
def Ch (m : ℕ) (l : List SV) : Prop := l.length = m ∧ l.Pairwise (· ≤ ·) ∧ ∀ X ∈ l, Vec m X

theorem Ch.swap {m : ℕ} {l : List SV} (h : Ch m l) : Ch m (l.map Prod.swap) := by
  refine ⟨by rw [List.length_map]; exact h.1, List.pairwise_map.mpr (h.2.1.imp (fun h1 => ⟨h1.2, h1.1⟩)), ?_⟩
  intro X hX
  obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
  exact (h.2.2 Y hY).swap

/-- The prism of an increasing list consists of increasing lists. -/
theorem pl_eq_zero_of_le {φ : SV → SV} (h1 : ∀ X, X ≤ φ X) (h2 : ∀ X Y, X ≤ Y → φ X ≤ φ Y) {l : List SV}
    (hl : l.Pairwise (· ≤ ·)) {F : List SV → ZMod 2}
    (h : ∀ t : List SV, t.length = l.length + 1 → t.Pairwise (· ≤ ·) → (∀ X ∈ t, X ∈ l ∨ ∃ Y ∈ l, X = φ Y) → F t = 0) :
    pl φ l F = 0 := by
  induction l generalizing F with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.pairwise_cons.mp hl
    have e1 : F (a :: φ a :: l.map φ) = 0 := by
      apply h
      · simp only [List.length_cons, List.length_map]
      · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_map.mpr (hl'.imp (fun h3 => h2 _ _ h3))⟩⟩
        · intro X hX
          rcases List.mem_cons.mp hX with h3 | hX
          · rw [h3]
            exact h1 a
          · obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
            exact (ha Y hY).trans (h1 Y)
        · intro X hX
          obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
          exact h2 _ _ (ha Y hY)
      · intro X hX
        rcases List.mem_cons.mp hX with h3 | hX
        · exact Or.inl (List.mem_cons.mpr (Or.inl h3))
        · rcases List.mem_cons.mp hX with h3 | hX
          · exact Or.inr ⟨a, List.mem_cons_self, h3⟩
          · obtain ⟨Y, hY, h3⟩ := List.mem_map.mp hX
            exact Or.inr ⟨Y, List.mem_cons_of_mem _ hY, h3.symm⟩
    have e2 : pl φ l (fun t => F (a :: t)) = 0 := by
      apply ih hl'
      intro t ht hp hm
      apply h
      · rw [List.length_cons, ht, List.length_cons]
      · refine List.pairwise_cons.mpr ⟨?_, hp⟩
        intro X hX
        rcases hm X hX with h3 | ⟨Y, hY, rfl⟩
        · exact ha X h3
        · exact (ha Y hY).trans (h1 Y)
      · intro X hX
        rcases List.mem_cons.mp hX with h3 | hX
        · exact Or.inl (List.mem_cons.mpr (Or.inl h3))
        · rcases hm X hX with h3 | ⟨Y, hY, h3⟩
          · exact Or.inl (List.mem_cons_of_mem _ h3)
          · exact Or.inr ⟨Y, List.mem_cons_of_mem _ hY, h3⟩
    simp only [pl]
    rw [e1, e2, add_zero]

theorem HT_zero {m : ℕ} {z : (List SV → ZMod 2) → ZMod 2} (hz : ∀ F, (∀ l, Ch m l → F l = 0) → z F = 0)
    {F : List SV → ZMod 2} (hF : ∀ l, Ch (m + 1) l → F l = 0) : HT m z F = 0 := by
  have e1 : z (fun l => pl (ad (m + 1)) l F) = 0 := by
    apply hz
    intro l hl
    apply pl_eq_zero_of_le (le_ad (m + 1)) (fun X Y h => ad_le_ad (m + 1) h) hl.2.1
    intro t ht hp hm
    apply hF
    refine ⟨by rw [ht, hl.1], hp, fun X hX => ?_⟩
    rcases hm X hX with h | ⟨Y, hY, rfl⟩
    · exact (hl.2.2 X h).succ
    · exact (hl.2.2 Y hY).ad
  have e2 : z (fun l => F (un (m + 1) :: l.map (ad (m + 1)))) = 0 := by
    apply hz
    intro l hl
    apply hF
    refine ⟨by rw [List.length_cons, List.length_map, hl.1], ?_, ?_⟩
    · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_map.mpr (hl.2.1.imp (fun h => ad_le_ad (m + 1) h))⟩
      intro X hX
      obtain ⟨Y, -, rfl⟩ := List.mem_map.mp hX
      exact un_le_ad (m + 1) Y
    · intro X hX
      rcases List.mem_cons.mp hX with h | hX
      · rw [h]
        exact vec_un m
      · obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
        exact (hl.2.2 Y hY).ad
  show z (fun l => pl (ad (m + 1)) l F) + z (fun l => F (un (m + 1) :: l.map (ad (m + 1)))) = 0
  rw [e1, e2, add_zero]

/-- A function that vanishes on the increasing lists has sum `0`. -/
theorem ZT_zero (m : ℕ) (F : List SV → ZMod 2) (hF : ∀ l, Ch m l → F l = 0) : ZT m F = 0 := by
  induction m generalizing F with
  | zero => exact hF [] ⟨rfl, List.Pairwise.nil, fun X hX => absurd hX List.not_mem_nil⟩
  | succ m ih =>
    show HT m (ZT m) F + HT m (ZT m) (fun l => F (l.map Prod.swap)) = 0
    rw [HT_zero ih hF, HT_zero ih (fun l hl => hF _ hl.swap), add_zero]

/-! ### The count -/

section Count

variable {α : Type*}

theorem filter_length (p : α → Bool) (l : List α) : (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases h : p x
    · simp only [List.filter_cons, h, Bool.not_false, ite_true, List.length_cons]
      simp only [Bool.false_eq_true, ite_false]
      omega
    · simp only [List.filter_cons, h, Bool.not_true, ite_true, List.length_cons]
      simp only [Bool.false_eq_true, ite_false]
      omega

/-- Leaving out one entry of a list, after sorting the entries into black and white ones. -/
theorem dl_filter (p : α → Bool) (l : List α) (F : Fn α) :
    dl l (fun t => F (t.filter p) (t.filter (fun x => !p x))) = dd F (l.filter p) (l.filter (fun x => !p x)) := by
  induction l generalizing F with
  | nil =>
    show (0 : ZMod 2) = 0 + 0
    rw [add_zero]
  | cons x l ih =>
    cases h : p x
    · have e1 : ∀ t : List α, (x :: t).filter p = t.filter p := fun t => by simp [h]
      have e2 : ∀ t : List α, (x :: t).filter (fun y => !p y) = x :: t.filter (fun y => !p y) := fun t => by simp [h]
      have e := ih (fun a b => F a (x :: b))
      simp only [dl, e1, e2]
      rw [e]
      show F (l.filter p) (l.filter (fun y => !p y)) + (dl (l.filter p) (fun t => F t (x :: l.filter (fun y => !p y))) +
          dl (l.filter (fun y => !p y)) (fun t => F (l.filter p) (x :: t))) =
        dl (l.filter p) (fun t => F t (x :: l.filter (fun y => !p y))) + (F (l.filter p) (l.filter (fun y => !p y)) +
          dl (l.filter (fun y => !p y)) (fun t => F (l.filter p) (x :: t)))
      exact add_left_comm _ _ _
    · have e1 : ∀ t : List α, (x :: t).filter p = x :: t.filter p := fun t => by simp [h]
      have e2 : ∀ t : List α, (x :: t).filter (fun y => !p y) = t.filter (fun y => !p y) := fun t => by simp [h]
      have e := ih (fun a b => F (x :: a) b)
      simp only [dl, e1, e2]
      rw [e]
      show F (l.filter p) (l.filter (fun y => !p y)) + (dl (l.filter p) (fun t => F (x :: t) (l.filter (fun y => !p y))) +
          dl (l.filter (fun y => !p y)) (fun t => F (x :: l.filter p) t)) =
        (F (l.filter p) (l.filter (fun y => !p y)) + dl (l.filter p) (fun t => F (x :: t) (l.filter (fun y => !p y)))) +
          dl (l.filter (fun y => !p y)) (fun t => F (x :: l.filter p) t)
      exact (add_assoc _ _ _).symm

theorem mm_map (σ : α → α) (a b : List α) : mm (a.map σ) (b.map σ) = mm a b := by
  rcases a with _ | ⟨x, _ | ⟨x', a⟩⟩ <;> rcases b with _ | ⟨y, _ | ⟨y', b⟩⟩ <;> rfl

/-- The product of the colour factors depends only on the colours. -/
theorem Pr_map {c : α → ℕ} (σ : α → α) (N : ℕ) (a b : List α) (ha : ∀ x ∈ a, c (σ x) = c x) (hb : ∀ x ∈ b, c (σ x) = c x) :
    Pr c N (a.map σ) (b.map σ) = Pr c N a b := by
  induction N generalizing a b with
  | zero => rfl
  | succ N ih =>
    have h1 : ∀ l : List α, (∀ x ∈ l, c (σ x) = c x) → rest c N (l.map σ) = (rest c N l).map σ := by
      intro l hl
      unfold rest
      rw [List.filter_map]
      exact congrArg (List.map σ) (List.filter_congr (fun x hx => by
        show (!decide (c (σ x) = N)) = !decide (c x = N)
        rw [hl x hx]))
    have h2 : ∀ l : List α, (∀ x ∈ l, c (σ x) = c x) → cls c N (l.map σ) = (cls c N l).map σ := by
      intro l hl
      unfold cls
      rw [List.filter_map]
      exact congrArg (List.map σ) (List.filter_congr (fun x hx => by
        show decide (c (σ x) = N) = decide (c x = N)
        rw [hl x hx]))
    have h3 : ∀ a b : List α, mj N (a.map σ) (b.map σ) = mj N a b := by
      intro a b
      unfold mj
      rw [mm_map, mm_map]
    show Pr c N (rest c N (a.map σ)) (rest c N (b.map σ)) * mj N (cls c N (a.map σ)) (cls c N (b.map σ)) =
      Pr c N (rest c N a) (rest c N b) * mj N (cls c N a) (cls c N b)
    rw [h1 a ha, h1 b hb, h2 a ha, h2 b hb, h3, ih _ _ (fun x hx => ha x ((mem_rest c N).mp hx).1)
      (fun x hx => hb x ((mem_rest c N).mp hx).1)]

end Count

theorem comparable_of_pairwise {l : List SV} (h : l.Pairwise (· ≤ ·)) {X Y : SV} (hX : X ∈ l) (hY : Y ∈ l) :
    X ≤ Y ∨ Y ≤ X := by
  induction l with
  | nil => exact absurd hX List.not_mem_nil
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hX with h1 | h1
    · rcases List.mem_cons.mp hY with h2 | h2
      · rw [h1, h2]
        exact Or.inl le_rfl
      · rw [h1]
        exact Or.inl (ha Y h2)
    · rcases List.mem_cons.mp hY with h2 | h2
      · rw [h2]
        exact Or.inr (ha X h1)
      · exact ih hl h1 h2

/-- The number of the maximal chains that `sg` counts is odd, if `κ X < N` for all pairs `X` of sets. Here `sg` is taken of the list of the
members `X` with `s X = true` and the list of those with `s X = false`. -/
theorem ZT_sg {n N : ℕ} (s : SV → Bool) (κ : SV → ℕ) (hκ : ∀ X, κ X < N) (hs : ∀ X, Vec n X → s X.swap = !s X)
    (hκs : ∀ X, Vec n X → κ X.swap = κ X)
    (hc : ∀ X Y, Vec n X → Vec n Y → X ≤ Y → κ X = κ Y → s X = s Y) :
    ZT n (fun l => sg κ N (l.filter s) (l.filter (fun X => !s X))) = 1 := by
  obtain ⟨f, hf⟩ : ∃ f : List SV → ZMod 2, ∀ l, f l = sg κ N (l.filter s) (l.filter (fun X => !s X)) := ⟨_, fun _ => rfl⟩
  -- the counting step
  have hstep : ∀ m, m ≤ n → ∀ l, Ch m l → dl l f = f l + f (l.map Prod.swap) := by
    intro m hm l hl
    have hV : ∀ X ∈ l, Vec n X := fun X hX => (hl.2.2 X hX).mono hm
    have e1 : dl l f = dd (sg κ N) (l.filter s) (l.filter (fun X => !s X)) := by
      rw [← dl_filter s l (sg κ N)]
      exact congrArg (dl l) (funext hf)
    have e2 : (l.map Prod.swap).filter s = (l.filter (fun X => !s X)).map Prod.swap := by
      rw [List.filter_map]
      exact congrArg (List.map Prod.swap) (List.filter_congr (fun X hX => hs X (hV X hX)))
    have e3 : (l.map Prod.swap).filter (fun X => !s X) = (l.filter s).map Prod.swap := by
      rw [List.filter_map]
      exact congrArg (List.map Prod.swap) (List.filter_congr (fun X hX => by
        show (!s X.swap) = s X
        rw [hs X (hV X hX), Bool.not_not]))
    have e4 : f (l.map Prod.swap) = sw (sg κ N) (l.filter s) (l.filter (fun X => !s X)) := by
      rw [hf, e2, e3]
      show rs (Pr κ N _ _) = rs (Pr κ N _ _)
      rw [Pr_map Prod.swap N _ _ (fun X hX => hκs X (hV X (List.mem_filter.mp hX).1))
        (fun X hX => hκs X (hV X (List.mem_filter.mp hX).1))]
    rw [e1, e4, hf l]
    refine sg_dd hκ (fun X hX Y hY h => ?_)
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hX
    obtain ⟨h3, h4⟩ := List.mem_filter.mp hY
    have h5 : s Y = false := by simpa using h4
    have h6 : s X = s Y := by
      rcases comparable_of_pairwise hl.2.1 h1 h3 with h7 | h7
      · exact hc X Y (hV X h1) (hV Y h3) h7 h
      · exact (hc Y X (hV Y h3) (hV X h1) h7 h.symm).symm
    rw [h2, h5] at h6
    exact Bool.noConfusion h6
  -- the sum of `f` over the maximal chains is `1`
  have hone : ∀ m, m ≤ n → ZT m f = 1 := by
    intro m
    induction m with
    | zero =>
      intro _
      show f [] = 1
      rw [hf]
      exact sg_nil κ N
    | succ m ih =>
      intro hm
      have h1 : HT m (ZT m) (fun l => (f l + f (l.map Prod.swap)) + dl l f) = 0 :=
        HT_zero (ZT_zero m) (fun l hl => by
          show (f l + f (l.map Prod.swap)) + dl l f = 0
          rw [hstep (m + 1) hm l hl, z2])
      rw [HT_add (ZT_add m) (fun l => f l + f (l.map Prod.swap)) (fun l => dl l f), HT_bd (ZT_add m) (ZT_dl m) f, ih (by omega),
        HT_add (ZT_add m) f (fun l => f (l.map Prod.swap))] at h1
      exact z2_eq h1
  rw [show (fun l => sg κ N (l.filter s) (l.filter (fun X => !s X))) = f from funext (fun l => (hf l).symm)]
  exact hone n le_rfl

/-- Some increasing list of `n` nonzero sign vectors is counted. -/
theorem exists_counted {n N : ℕ} (s : SV → Bool) (κ : SV → ℕ) (hκ : ∀ X, κ X < N) (hs : ∀ X, Vec n X → s X.swap = !s X)
    (hκs : ∀ X, Vec n X → κ X.swap = κ X)
    (hc : ∀ X Y, Vec n X → Vec n Y → X ≤ Y → κ X = κ Y → s X = s Y) :
    ∃ l, Ch n l ∧ sg κ N (l.filter s) (l.filter (fun X => !s X)) ≠ 0 := by
  by_contra h
  have h1 := ZT_sg s κ hκ hs hκs hc
  have h0 : ZT n (fun l => sg κ N (l.filter s) (l.filter (fun X => !s X))) = 0 := ZT_zero n _ (fun l hl => by
    by_contra h2
    exact h ⟨l, hl, h2⟩)
  rw [h0] at h1
  exact absurd h1 (by decide)

/-- Tucker's lemma if `κ X < N` for all pairs `X` of sets (`tucker` needs this only for sign vectors). -/
theorem tucker_aux {n N : ℕ} (s : SV → Bool) (κ : SV → ℕ) (hκ : ∀ X, κ X < N) (hs : ∀ X, Vec n X → s X.swap = !s X)
    (hκs : ∀ X, Vec n X → κ X.swap = κ X)
    (hc : ∀ X Y, Vec n X → Vec n Y → X ≤ Y → κ X = κ Y → s X = s Y) : n ≤ N := by
  obtain ⟨l, hl, h⟩ := exists_counted s κ hκ hs hκs hc
  have h3 : Pr κ N (l.filter s) (l.filter (fun X => !s X)) ≠ 0 := by
    intro e
    apply h
    show rs (Pr κ N _ _) = 0
    rw [e]
    decide
  have h4 := Pr_length κ N _ _ (fun X _ => hκ X) (fun X _ => hκ X) h3
  have h5 := filter_length s l
  have h6 := hl.1
  omega

/-- **Tucker's lemma** for sign vectors, with the label `± (κ X + 1)` for `X`, where the sign is `+` if `s X`: if `-X` has the
opposite label and no two comparable vectors have opposite labels, then there are at least `n` absolute values. -/
theorem tucker {n N : ℕ} (s : SV → Bool) (κ : SV → ℕ) (hκ : ∀ X, Vec n X → κ X < N) (hs : ∀ X, Vec n X → s X.swap = !s X)
    (hκs : ∀ X, Vec n X → κ X.swap = κ X)
    (hc : ∀ X Y, Vec n X → Vec n Y → X ≤ Y → κ X = κ Y → s X = s Y) : n ≤ N := by
  classical
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) (hκ _ (vec_un m))
  obtain ⟨κ', hκ'⟩ : ∃ κ' : SV → ℕ, ∀ X, κ' X = if Vec (m + 1) X then κ X else 0 := ⟨_, fun _ => rfl⟩
  have e : ∀ X, Vec (m + 1) X → κ' X = κ X := fun X hX => by rw [hκ', ite_eq_left hX]
  refine tucker_aux s κ' ?_ hs (fun X hX => ?_) (fun X Y hX hY hXY h => ?_)
  · intro X
    rw [hκ']
    split_ifs with h
    · exact hκ X h
    · exact hN
  · rw [e X hX, e _ hX.swap]
    exact hκs X hX
  · rw [e X hX, e Y hY] at h
    exact hc X Y hX hY hXY h

/-- Integer labels `lam X` as signs and numbers: they satisfy the hypotheses of `tucker`. -/
theorem int_labels {n m : ℕ} (lam : SV → ℤ) (h0 : ∀ X, Vec n X → lam X ≠ 0) (h1 : ∀ X, Vec n X → (lam X).natAbs ≤ m)
    (h2 : ∀ X, Vec n X → lam X.swap = -lam X) (h3 : ∀ X Y, Vec n X → Vec n Y → X ≤ Y → lam X ≠ -lam Y) :
    (∀ X, Vec n X → (lam X).natAbs - 1 < m) ∧ (∀ X, Vec n X → decide (0 < lam X.swap) = !decide (0 < lam X)) ∧
      (∀ X, Vec n X → (lam X.swap).natAbs - 1 = (lam X).natAbs - 1) ∧
      ∀ X Y, Vec n X → Vec n Y → X ≤ Y → (lam X).natAbs - 1 = (lam Y).natAbs - 1 → decide (0 < lam X) = decide (0 < lam Y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X hX
    have h4 := h0 X hX
    have h5 := h1 X hX
    show (lam X).natAbs - 1 < m
    omega
  · intro X hX
    have h4 := h0 X hX
    show decide (0 < lam X.swap) = !decide (0 < lam X)
    rw [h2 X hX]
    by_cases h5 : 0 < lam X
    · have h6 : ¬ 0 < -lam X := by omega
      rw [decide_eq_true h5, decide_eq_false h6]
      rfl
    · have h6 : 0 < -lam X := by omega
      rw [decide_eq_false h5, decide_eq_true h6]
      rfl
  · intro X hX
    show (lam X.swap).natAbs - 1 = (lam X).natAbs - 1
    rw [h2 X hX, Int.natAbs_neg]
  · intro X Y hX hY hXY h
    have h4 := h0 X hX
    have h5 := h0 Y hY
    have h6 := h3 X Y hX hY hXY
    have h7 : (lam X).natAbs - 1 = (lam Y).natAbs - 1 := h
    show decide (0 < lam X) = decide (0 < lam Y)
    have h8 : lam X = lam Y := by omega
    rw [h8]

/-- **Tucker's lemma** with integer labels (Lemma 10.4 of the note, first statement): let `lam` give every nonzero sign vector on
`n` coordinates one of the labels `±1, …, ±m`, such that `lam (-X) = -lam X` for all `X` and `lam X ≠ -lam Y` whenever `X ≤ Y`. Then
`m ≥ n`. -/
theorem tucker_int {n m : ℕ} (lam : SV → ℤ) (h0 : ∀ X, Vec n X → lam X ≠ 0) (h1 : ∀ X, Vec n X → (lam X).natAbs ≤ m)
    (h2 : ∀ X, Vec n X → lam X.swap = -lam X) (h3 : ∀ X Y, Vec n X → Vec n Y → X ≤ Y → lam X ≠ -lam Y) : n ≤ m := by
  obtain ⟨a, b, c, d⟩ := int_labels lam h0 h1 h2 h3
  exact tucker (fun X => decide (0 < lam X)) (fun X => (lam X).natAbs - 1) a b c d

end SGCrit.Ordered
