import SGCrit.Six

/-!
# Six-chromatic Schrijver graphs: counts, symmetries and the colourings used (Section 6 of the note)

* `vw_arc`, `Norm6.len0` ... `len3`: `vⱼ + wⱼ` is the length of the arc `j`; `even0` ... `even3` and `odd0` ...
  `odd3`: `vⱼ = wⱼ` on an arc of even length, `vⱼ = wⱼ ± 1` on an arc of odd length (`card_odd_arc`).
* `card_inter_flip`: `|flip g ∩ flip h|` is the sum over the arcs on which `g` and `h` agree.
* `swap` exchanges `V` and `W`; `rotA`, `rotB`, `rotC` rotate `a`, `b`, `c` to `0`; colourings pull back.
* `regular_of`: if no element of `D` is next to another and no element of `W` has both neighbours in `D`, then `V` is
  regular (the note's gap argument).
* `basic6`, `thm11_6`: the basic colouring and Theorem 1.1 in this setting.
-/

namespace SGCrit

variable {n k : ℕ}

/-- On an arc inside `V ∪ W`, the sets `V` and `W` together have as many elements as the arc. -/
theorem vw_arc {V W : SGVert n k} (hd : Disjoint V.1 W.1) {lo hi : ℕ} (hhi : hi ≤ n)
    (hin : ∀ x : Fin n, lo < x.val → x.val < hi → x ∈ V.1 ∪ W.1) :
    (V.1.filter (· ∈ arcSet lo hi)).card + (W.1.filter (· ∈ arcSet lo hi)).card = hi - lo - 1 := by
  rw [← card_arcSet (n := n) hhi]
  have h1 : ((arcSet lo hi : Finset (Fin n)).filter (· ∈ V.1)).card +
      ((arcSet lo hi : Finset (Fin n)).filter (· ∉ V.1)).card = (arcSet lo hi : Finset (Fin n)).card :=
    Finset.card_filter_add_card_filter_not _
  have e1 : (arcSet lo hi : Finset (Fin n)).filter (· ∈ V.1) = V.1.filter (· ∈ arcSet lo hi) := by
    ext x
    simp only [Finset.mem_filter]
    tauto
  have e2 : (arcSet lo hi : Finset (Fin n)).filter (· ∉ V.1) = W.1.filter (· ∈ arcSet lo hi) := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hA, hV⟩
      have := hin x (mem_arcSet.mp hA).1 (mem_arcSet.mp hA).2
      rcases Finset.mem_union.mp this with h | h
      · exact absurd h hV
      · exact ⟨h, hA⟩
    · rintro ⟨hW, hA⟩
      exact ⟨hA, fun hV => Finset.disjoint_left.mp hd hV hW⟩
  rw [e1, e2] at h1
  exact h1

/-- For two disjoint sets, the intersection of two choices among them. -/
theorem card_inter_ite {VA WA : Finset (Fin n)} (hd : Disjoint VA WA) (g h : Bool) :
    ((if g then VA else WA) ∩ (if h then VA else WA)).card =
      if g = h then (if g then VA.card else WA.card) else 0 := by
  have e : VA ∩ WA = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hd
  cases g <;> cases h
  · simp
  · simp [Finset.inter_comm, e]
  · simp [e]
  · simp

theorem rot_val (r : ℕ) (x : Fin n) (hr : r < n) :
    (rot r x).val = if x.val + r < n then x.val + r else x.val + r - n := by
  show (x.val + r) % n = _
  have hx := x.isLt
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

namespace Norm6

variable (N : Norm6 n k)

theorem len0 : N.v0 + N.w0 = N.a - 1 := by
  have h := vw_arc N.hd (lo := 0) (hi := N.a) (by have := N.hab; have := N.hbc; have := N.hc; omega) N.in0
  show (N.V.1.filter (· ∈ arcSet 0 N.a)).card + (N.W.1.filter (· ∈ arcSet 0 N.a)).card = N.a - 1
  omega

theorem len1 : N.v1 + N.w1 = N.b - N.a - 1 := by
  have h := vw_arc N.hd (lo := N.a) (hi := N.b) (by have := N.hbc; have := N.hc; omega) N.in1
  show (N.V.1.filter (· ∈ arcSet N.a N.b)).card + (N.W.1.filter (· ∈ arcSet N.a N.b)).card = N.b - N.a - 1
  omega

theorem len2 : N.v2 + N.w2 = N.c - N.b - 1 := by
  have h := vw_arc N.hd (lo := N.b) (hi := N.c) (by have := N.hc; omega) N.in2
  show (N.V.1.filter (· ∈ arcSet N.b N.c)).card + (N.W.1.filter (· ∈ arcSet N.b N.c)).card = N.c - N.b - 1
  omega

theorem len3 : N.v3 + N.w3 = n - N.c - 1 := by
  have h := vw_arc N.hd (lo := N.c) (hi := n) le_rfl N.in3
  show (N.V.1.filter (· ∈ arcSet N.c n)).card + (N.W.1.filter (· ∈ arcSet N.c n)).card = n - N.c - 1
  omega

theorem even0 (h : (N.a - 0 - 1) % 2 = 0) : N.v0 = N.w0 :=
  card_even_arc (V := N.V) (W := N.W) (lo := 0) (hi := N.a)
    (by have := N.hab; have := N.hbc; have := N.hc; omega) h N.in0

theorem even1 (h : (N.b - N.a - 1) % 2 = 0) : N.v1 = N.w1 :=
  card_even_arc (V := N.V) (W := N.W) (lo := N.a) (hi := N.b) (by have := N.hbc; have := N.hc; omega) h N.in1

theorem even2 (h : (N.c - N.b - 1) % 2 = 0) : N.v2 = N.w2 :=
  card_even_arc (V := N.V) (W := N.W) (lo := N.b) (hi := N.c) (by have := N.hc; omega) h N.in2

theorem even3 (h : (n - N.c - 1) % 2 = 0) : N.v3 = N.w3 :=
  card_even_arc (V := N.V) (W := N.W) (lo := N.c) (hi := n) le_rfl h N.in3

theorem odd0 (h : (N.a - 0 - 1) % 2 = 1) (f : Fin n) (hf : f.val = 0 + 1) :
    (f ∈ N.V.1 → N.v0 = N.w0 + 1) ∧ (f ∉ N.V.1 → N.w0 = N.v0 + 1) :=
  card_odd_arc N.hd (lo := 0) (hi := N.a) (by have := N.hab; have := N.hbc; have := N.hc; omega) h N.in0 f hf

theorem odd1 (h : (N.b - N.a - 1) % 2 = 1) (f : Fin n) (hf : f.val = N.a + 1) :
    (f ∈ N.V.1 → N.v1 = N.w1 + 1) ∧ (f ∉ N.V.1 → N.w1 = N.v1 + 1) :=
  card_odd_arc N.hd (lo := N.a) (hi := N.b) (by have := N.hbc; have := N.hc; omega) h N.in1 f hf

theorem odd2 (h : (N.c - N.b - 1) % 2 = 1) (f : Fin n) (hf : f.val = N.b + 1) :
    (f ∈ N.V.1 → N.v2 = N.w2 + 1) ∧ (f ∉ N.V.1 → N.w2 = N.v2 + 1) :=
  card_odd_arc N.hd (lo := N.b) (hi := N.c) (by have := N.hc; omega) h N.in2 f hf

theorem odd3 (h : (n - N.c - 1) % 2 = 1) (f : Fin n) (hf : f.val = N.c + 1) :
    (f ∈ N.V.1 → N.v3 = N.w3 + 1) ∧ (f ∉ N.V.1 → N.w3 = N.v3 + 1) :=
  card_odd_arc N.hd (lo := N.c) (hi := n) le_rfl h N.in3 f hf

/-- The size of `flip g ∩ flip h`: the sum over the arcs on which `g` and `h` agree. -/
theorem card_inter_flip (g₀ g₁ g₂ g₃ h₀ h₁ h₂ h₃ : Bool) :
    (N.flip g₀ g₁ g₂ g₃ ∩ N.flip h₀ h₁ h₂ h₃).card =
      (if g₀ = h₀ then (if g₀ then N.v0 else N.w0) else 0) + (if g₁ = h₁ then (if g₁ then N.v1 else N.w1) else 0) +
      (if g₂ = h₂ then (if g₂ then N.v2 else N.w2) else 0) +
      (if g₃ = h₃ then (if g₃ then N.v3 else N.w3) else 0) := by
  have hsub : N.flip g₀ g₁ g₂ g₃ ∩ N.flip h₀ h₁ h₂ h₃ ⊆ N.V.1 ∪ N.W.1 :=
    fun x hx => N.flip_sub _ _ _ _ (Finset.mem_inter.mp hx).1
  rw [N.card4 _ hsub, Finset.filter_inter_distrib, Finset.filter_inter_distrib, Finset.filter_inter_distrib,
    Finset.filter_inter_distrib, N.flip_filter N.sel_A0, N.flip_filter N.sel_A0, N.flip_filter N.sel_A1,
    N.flip_filter N.sel_A1, N.flip_filter N.sel_A2, N.flip_filter N.sel_A2, N.flip_filter N.sel_A3,
    N.flip_filter N.sel_A3]
  have hd' : ∀ A : Finset (Fin n), Disjoint (N.V.1.filter (· ∈ A)) (N.W.1.filter (· ∈ A)) :=
    fun A => Finset.disjoint_filter_filter N.hd
  rw [card_inter_ite (hd' _), card_inter_ite (hd' _), card_inter_ite (hd' _), card_inter_ite (hd' _)]
  rfl

/-! ### Symmetries -/

/-- Exchange `V` and `W`. -/
def swap : Norm6 n k where
  V := N.W
  W := N.V
  hn := N.hn
  hk := N.hk
  hadj := N.hadj.symm
  inter := ⟨N.inter.2, N.inter.1⟩
  a := N.a
  b := N.b
  c := N.c
  ha := N.ha
  hab := N.hab
  hbc := N.hbc
  hc := N.hc
  hD := fun x => by
    rw [Finset.union_comm]
    exact N.hD x

theorem colorable_of_swap {m : ℕ} (h : ((SG n k).deleteEdges {s(N.swap.V, N.swap.W)}).Colorable m) :
    ((SG n k).deleteEdges {s(N.V, N.W)}).Colorable m := by
  rw [Sym2.eq_swap]
  exact h

theorem rot_hD (d : ℕ) (hdn : d < n) {x : Fin n} :
    x ∉ rotSet (n - d) N.V.1 ∪ rotSet (n - d) N.W.1 ↔
      ((rot d x).val = 0 ∨ (rot d x).val = N.a ∨ (rot d x).val = N.b ∨ (rot d x).val = N.c) := by
  have hr : n - d ≤ n := Nat.sub_le _ _
  rw [Finset.mem_union, mem_rotSet_iff hr, mem_rotSet_iff hr, show n - (n - d) = d by omega,
    ← Finset.mem_union, N.hD]

/-- Rotate `a` to `0` (possible when `a - 1 ∉ D`). -/
def rotA (h : 2 ≤ N.a) : Norm6 n k where
  V := rotV (n - N.a) N.V
  W := rotV (n - N.a) N.W
  hn := N.hn
  hk := N.hk
  hadj := rotV_adj _ N.hadj
  inter := N.inter.rotSet _
  a := N.b - N.a
  b := N.c - N.a
  c := n - N.a
  ha := by have := N.ha; have := N.hab; have := N.hbc; have := N.hc; omega
  hab := by have := N.ha; have := N.hab; have := N.hbc; have := N.hc; omega
  hbc := by have := N.ha; have := N.hab; have := N.hbc; have := N.hc; omega
  hc := by have := N.ha; have := N.hab; have := N.hbc; have := N.hc; omega
  hD := fun x => by
    have := N.hab
    have := N.hbc
    have := N.hc
    have hx := x.isLt
    show x ∉ rotSet (n - N.a) N.V.1 ∪ rotSet (n - N.a) N.W.1 ↔ _
    rw [N.rot_hD N.a (by omega), rot_val N.a x (by omega)]
    split_ifs <;> omega

/-- Rotate `b` to `0` (possible when `b - 1 ∉ D`). -/
def rotB (h : N.a + 2 ≤ N.b) : Norm6 n k where
  V := rotV (n - N.b) N.V
  W := rotV (n - N.b) N.W
  hn := N.hn
  hk := N.hk
  hadj := rotV_adj _ N.hadj
  inter := N.inter.rotSet _
  a := N.c - N.b
  b := n - N.b
  c := n - N.b + N.a
  ha := by have := N.ha; have := N.hab; have := N.hbc; have := N.hc; omega
  hab := by have := N.ha; have := N.hab; have := N.hbc; have := N.hc; omega
  hbc := by have := N.ha; have := N.hab; have := N.hbc; have := N.hc; omega
  hc := by have := N.ha; have := N.hab; have := N.hbc; have := N.hc; omega
  hD := fun x => by
    have := N.ha
    have := N.hbc
    have := N.hc
    have hx := x.isLt
    show x ∉ rotSet (n - N.b) N.V.1 ∪ rotSet (n - N.b) N.W.1 ↔ _
    rw [N.rot_hD N.b (by omega), rot_val N.b x (by omega)]
    split_ifs <;> omega

/-- Rotate `c` to `0` (possible when `c - 1 ∉ D`). -/
def rotC (h : N.b + 2 ≤ N.c) : Norm6 n k where
  V := rotV (n - N.c) N.V
  W := rotV (n - N.c) N.W
  hn := N.hn
  hk := N.hk
  hadj := rotV_adj _ N.hadj
  inter := N.inter.rotSet _
  a := n - N.c
  b := n - N.c + N.a
  c := n - N.c + N.b
  ha := by have := N.ha; have := N.hab; have := N.hbc; have := N.hc; omega
  hab := by have := N.ha; omega
  hbc := by have := N.ha; have := N.hab; have := N.hbc; have := N.hc; omega
  hc := by have := N.ha; have := N.hab; have := N.hbc; have := N.hc; omega
  hD := fun x => by
    have := N.ha
    have := N.hab
    have := N.hc
    have hx := x.isLt
    show x ∉ rotSet (n - N.c) N.V.1 ∪ rotSet (n - N.c) N.W.1 ↔ _
    rw [N.rot_hD N.c (by omega), rot_val N.c x (by omega)]
    split_ifs <;> omega

theorem colorable_of_rotA {h : 2 ≤ N.a} {m : ℕ}
    (hc : ((SG n k).deleteEdges {s((N.rotA h).V, (N.rotA h).W)}).Colorable m) :
    ((SG n k).deleteEdges {s(N.V, N.W)}).Colorable m := colorable_of_rot (n - N.a) hc

theorem colorable_of_rotB {h : N.a + 2 ≤ N.b} {m : ℕ}
    (hc : ((SG n k).deleteEdges {s((N.rotB h).V, (N.rotB h).W)}).Colorable m) :
    ((SG n k).deleteEdges {s(N.V, N.W)}).Colorable m := colorable_of_rot (n - N.b) hc

theorem colorable_of_rotC {h : N.b + 2 ≤ N.c} {m : ℕ}
    (hc : ((SG n k).deleteEdges {s((N.rotC h).V, (N.rotC h).W)}).Colorable m) :
    ((SG n k).deleteEdges {s(N.V, N.W)}).Colorable m := colorable_of_rot (n - N.c) hc

/-! ### Regularity -/

/-- The gap argument: if no two elements of `D` are consecutive and no element of `W` has both neighbours in `D`,
then `V` is regular. -/
theorem regular_of (hiso : ∀ x : Fin n, x ∉ N.V.1 ∪ N.W.1 → cycSucc x ∈ N.V.1 ∪ N.W.1)
    (hnoW : ∀ w : Fin n, w ∈ N.W.1 → cycPred w ∈ N.V.1 ∪ N.W.1 ∨ cycSucc w ∈ N.V.1 ∪ N.W.1) :
    IsRegular N.V.1 := by
  have hn3 : 3 ≤ n := by have := N.n_ge; omega
  have cons : ∀ x : Fin n, x ∈ N.V.1 ∪ N.W.1 → cycSucc x ∈ N.V.1 ∪ N.W.1 →
      x ∈ N.V.1 ∨ cycSucc x ∈ N.V.1 := by
    intro x hx hx'
    by_cases hxV : x ∈ N.V.1
    · exact Or.inl hxV
    · exact Or.inr ((succ_mem_V_iff (V := N.V) (W := N.W) hx hx').mpr hxV)
  intro i
  by_cases h0 : i ∈ N.V.1 ∪ N.W.1 <;> by_cases h1 : cycSucc i ∈ N.V.1 ∪ N.W.1
  · rcases cons i h0 h1 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · -- `i + 1 ∈ D`, so its neighbours lie in `V ∪ W` and alternate
    have h2 := hiso _ h1
    have hp : cycPred (cycSucc i) ∈ N.V.1 ∪ N.W.1 := by
      rw [cycPred_cycSucc]
      exact h0
    have halt := N.inter.alt_nbr hn3 h1 h2
    by_cases hiV : i ∈ N.V.1
    · exact Or.inl hiV
    · right; right
      have hiW : cycPred (cycSucc i) ∈ N.W.1 := by
        rw [cycPred_cycSucc]
        rcases Finset.mem_union.mp h0 with h | h
        · exact absurd h hiV
        · exact h
      exact halt.2 hiW
  · -- `i ∈ D` and `i + 1 ∈ V ∪ W`
    by_cases h2 : cycSucc (cycSucc i) ∈ N.V.1 ∪ N.W.1
    · rcases cons _ h1 h2 with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · -- `i + 1` has both neighbours in `D`, so it lies in `V`
      by_cases hV : cycSucc i ∈ N.V.1
      · exact Or.inr (Or.inl hV)
      · exfalso
        have hW : cycSucc i ∈ N.W.1 := by
          rcases Finset.mem_union.mp h1 with h | h
          · exact absurd h hV
          · exact h
        rcases hnoW _ hW with h | h
        · rw [cycPred_cycSucc] at h
          exact h0 h
        · exact h2 h
  · exact absurd (hiso i h0) h1

/-! ### The colourings -/

theorem five (M : Norm6 n k) : n - 2 * k + 1 = 5 := by
  have := M.hn
  omega

/-- Theorem 1.1 when `V` is regular. -/
theorem thm11_6 (hreg : IsRegular N.V.1) : ((SG n k).deleteEdges {s(N.V, N.W)}).Colorable 5 := by
  have h := colouring n k N.V N.W hreg N.hadj
  rw [N.five] at h
  exact h

/-- The basic colouring, when `{V, W}` is the only special edge. -/
theorem basic6 (honly : ∀ X' Y' : Finset (Fin n), IsSpecialPair k N.V.1 N.W.1 X' Y' → X' = N.V.1 ∨ X' = N.W.1) :
    ((SG n k).deleteEdges {s(N.V, N.W)}).Colorable 5 := by
  rw [← N.five]
  refine basic_colouring N.V N.W N.hadj ?_
  intro X' Y' hs
  rcases honly X' Y' hs with h | h
  · subst h
    exact Or.inl ⟨rfl, (right_unique N.hd (vw_special N.hd) hs).symm⟩
  · subst h
    exact Or.inr ⟨rfl, (right_unique N.hd (vw_special N.hd).symm hs).symm⟩

/-- Lemma 5.1 for the special edge `{flip g, flip ¬g}`, with `c ∈ D` whose two neighbours lie in the same end. -/
theorem app51 {g₀ g₁ g₂ g₃ : Bool} (hcard : (N.flip g₀ g₁ g₂ g₃).card = k)
    (honly : ∀ X' Y' : Finset (Fin n), IsSpecialPair k N.V.1 N.W.1 X' Y' →
      X' = N.V.1 ∨ X' = N.W.1 ∨ X' = N.flip g₀ g₁ g₂ g₃ ∨ X' = N.flip (!g₀) (!g₁) (!g₂) (!g₃))
    (c : Fin n) (hc : c ∉ N.V.1 ∪ N.W.1) (hp : cycPred c ∈ N.V.1 ∪ N.W.1) (hq : cycSucc c ∈ N.V.1 ∪ N.W.1)
    (hsame : cycPred c ∈ N.flip g₀ g₁ g₂ g₃ ↔ cycSucc c ∈ N.flip g₀ g₁ g₂ g₃) :
    ((SG n k).deleteEdges {s(N.V, N.W)}).Colorable 5 := by
  have hflip := N.flip_special hcard
  rw [← N.five]
  have hcV : c ∉ N.V.1 := fun h => hc (Finset.mem_union_left _ h)
  have hcW : c ∉ N.W.1 := fun h => hc (Finset.mem_union_right _ h)
  have hpairs : ∀ X' Y' : Finset (Fin n), IsSpecialPair k N.V.1 N.W.1 X' Y' →
      (X' = N.V.1 ∧ Y' = N.W.1) ∨ (X' = N.W.1 ∧ Y' = N.V.1) ∨
      (X' = N.flip g₀ g₁ g₂ g₃ ∧ Y' = N.flip (!g₀) (!g₁) (!g₂) (!g₃)) ∨
      (X' = N.flip (!g₀) (!g₁) (!g₂) (!g₃) ∧ Y' = N.flip g₀ g₁ g₂ g₃) :=
    fun X' Y' hs => pair_of_left N.hd hflip hs (honly X' Y' hs)
  have hpred : ∀ x : Fin n, cycSucc x = c → x = cycPred c := fun x hx => by rw [← hx, cycPred_cycSucc]
  have hY : ∀ x, x ∈ N.V.1 ∪ N.W.1 → x ∉ N.flip g₀ g₁ g₂ g₃ → x ∈ N.flip (!g₀) (!g₁) (!g₂) (!g₃) :=
    fun x h1 h2 => (N.flip_compl g₀ g₁ g₂ g₃).mpr ⟨h1, h2⟩
  by_cases hin : cycPred c ∈ N.flip g₀ g₁ g₂ g₃
  · refine lemma51 n k N.V N.W (N.flip (!g₀) (!g₁) (!g₂) (!g₃)) (N.flip g₀ g₁ g₂ g₃) c N.hadj hflip.symm ?_
      hcV hcW (fun x hx => by rw [hpred x hx]; exact hin) (hsame.mp hin)
    intro X' Y' hs
    rcases hpairs X' Y' hs with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
  · exact lemma51 n k N.V N.W (N.flip g₀ g₁ g₂ g₃) (N.flip (!g₀) (!g₁) (!g₂) (!g₃)) c N.hadj hflip hpairs hcV hcW
      (fun x hx => by rw [hpred x hx]; exact hY _ hp hin) (hY _ hq (fun h => hin (hsame.mpr h)))

end Norm6

end SGCrit
