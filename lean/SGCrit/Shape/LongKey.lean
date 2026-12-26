import SGCrit.Colouring

/-!
# Isolated positions outside `V ∪ W` and a long component: the key lemma

Let `VW` be an edge of `SG(n,k)`, `d = n - 2k` and `D = [n] \ (V ∪ W)`, with these properties (`LEdge`; `0 ∈ V` after a rotation and an
exchange of the ends):

* every `c ∈ D` has one neighbour in `V` and the other one in `W` (this holds for an interlacing edge if no two elements of `D` are
  consecutive); `c` has type A if `c + 1 ∈ V`, and type B if `c + 1 ∈ W`;
* the positions `0, …, d + 1` lie in `V ∪ W`: the component of `0` has at least `d + 2` elements.

`LEdge.key`: if a vertex `U` of `SG(n,k)` meets `D`, then some element of `U ∩ D` is not blocked for `U`, in the sense of the proof of
Theorem 1.1 (`LEdge.Blocks`). There the end `V` is regular; here the long component takes the place of regularity. Every vertex `U` meets
the long component, because an independent set contained in `2k - 2` consecutive positions has at most `k - 1` elements. If `c ∈ U ∩ D`
of type A is blocked, then `U` has no element of `V` in the long component, and if `c` has type B, no element of `W`. So the blocked
elements of `U ∩ D` all have the same type, and each of them has its own neighbour `c - 1` in `W` (type A) or in `V` (type B). Counting
gives `|U| ≤ k - 1`. -/

namespace SGCrit.Shape

/-- An edge of `SG(n,k)` with `0 ∈ V` whose complement `D` consists of isolated positions with one neighbour in `V` and one in `W`, and
whose component of `0` contains the positions `0, …, n - 2k + 1`. -/
structure LEdge (n k : ℕ) where
  /-- The end that contains `0`. -/
  V : Finset (Fin n)
  /-- The other end. -/
  W : Finset (Fin n)
  indV : CycIndep V
  indW : CycIndep W
  cardV : V.card = k
  cardW : W.card = k
  disj : Disjoint V W
  npos : 0 < n
  zero_mem : (⟨0, npos⟩ : Fin n) ∈ V
  nbrs : ∀ c : Fin n, c ∉ V → c ∉ W → (cycPred c ∈ W ∧ cycSucc c ∈ V) ∨ (cycPred c ∈ V ∧ cycSucc c ∈ W)
  long : ∀ x : Fin n, x.val < n - 2 * k + 2 → x ∈ V ∨ x ∈ W

namespace LEdge

variable {n k : ℕ} (E : LEdge n k)

/-- The first position `0`. -/
def z : Fin n := ⟨0, E.npos⟩

theorem z_mem : E.z ∈ E.V := E.zero_mem

theorem eq_z {x : Fin n} (h : x.val = 0) : x = E.z := Fin.ext h

/-- `x` lies in `D = [n] \ (V ∪ W)`. -/
def InD (x : Fin n) : Prop := x ∉ E.V ∧ x ∉ E.W

theorem not_W_of_V {x : Fin n} (h : x ∈ E.V) : x ∉ E.W := Finset.disjoint_left.mp E.disj h

theorem not_V_of_W {x : Fin n} (h : x ∈ E.W) : x ∉ E.V := fun h' => E.not_W_of_V h' h

theorem val_pos_of_not_V {x : Fin n} (h : x ∉ E.V) : 0 < x.val := by
  rcases Nat.eq_zero_or_pos x.val with h0 | h0
  · rw [E.eq_z h0] at h
    exact absurd E.z_mem h
  · exact h0

theorem mem_V_or_W_or_D (x : Fin n) : x ∈ E.V ∨ x ∈ E.W ∨ E.InD x := by
  by_cases hV : x ∈ E.V
  · exact Or.inl hV
  · by_cases hW : x ∈ E.W
    · exact Or.inr (Or.inl hW)
    · exact Or.inr (Or.inr ⟨hV, hW⟩)

theorem D_succ {c : Fin n} (hc : E.InD c) : cycSucc c ∈ E.V ∨ cycSucc c ∈ E.W := by
  rcases E.nbrs c hc.1 hc.2 with h | h
  · exact Or.inl h.2
  · exact Or.inr h.2

/-- The elements of `D` come after the long component. -/
theorem D_val {c : Fin n} (hc : E.InD c) : n - 2 * k + 2 ≤ c.val := by
  by_contra h
  rcases E.long c (by omega) with h1 | h1
  · exact hc.1 h1
  · exact hc.2 h1

/-- The base of `c ∈ D`: `V` if `c` has type A (`c + 1 ∈ V`), and `W` if `c` has type B. -/
def base (c : Fin n) : Finset (Fin n) := if cycSucc c ∈ E.V then E.V else E.W

theorem base_of_A {c : Fin n} (h : cycSucc c ∈ E.V) : E.base c = E.V := ite_eq_left h

theorem base_of_B {c : Fin n} (h : cycSucc c ∉ E.V) : E.base c = E.W := ite_eq_right h

/-- The properties of `Z_e` (with `c_e = c` and `Z_e ∩ U = ∅`) that the proof of `LEdge.key` uses, as in the proof of Lemma 3.1. -/
def Blocks (Z U : Finset (Fin n)) (c : Fin n) : Prop :=
  Z ⊆ E.V ∪ E.W ∧ Z.card = k ∧ Disjoint Z U ∧ cycSucc c ∉ Z ∧ c.val + 1 < n ∧
    ∀ x : Fin n, x.val < c.val → (x ∈ Z ↔ x ∈ E.base c)

theorem blocks_not_mem {Z U : Finset (Fin n)} {c : Fin n} (hZ : E.Blocks Z U c) {x : Fin n}
    (hxU : x ∈ U) (hx : x.val < c.val) : x ∉ E.base c := fun hxB =>
  Finset.disjoint_left.mp hZ.2.2.1 ((hZ.2.2.2.2.2 x hx).mpr hxB) hxU

/-- If `c = max (U ∩ D)` is blocked by `Z`, then
`|U ∩ (c, n)| + 1 + k ≤ |V ∩ (c, n)| + |W ∩ (c, n)| + |base(c) ∩ [0, c)|`. -/
theorem right_count {U Z : Finset (Fin n)} (hU : CycIndep U) {c : Fin n} (hcU : c ∈ U) (hcD : E.InD c)
    (hmax : ∀ x ∈ U, E.InD x → x.val ≤ c.val) (hZ : E.Blocks Z U c) :
    cnt (fun x => x ∈ U ∧ c.val < x.val) + 1 + k ≤
      cnt (fun x => x ∈ E.V ∧ c.val < x.val) + cnt (fun x => x ∈ E.W ∧ c.val < x.val) +
      cnt (fun x => x ∈ E.base c ∧ x.val < c.val) := by
  obtain ⟨hZsub, hZk, hZU, hZs, hcn, hZag⟩ := hZ
  have hsv : (cycSucc c).val = c.val + 1 := cycSucc_val_of_lt hcn
  have hcZ : c ∉ Z := fun h => by
    rcases Finset.mem_union.mp (hZsub h) with h' | h'
    · exact hcD.1 h'
    · exact hcD.2 h'
  have hZsplit := Edge.cnt_split_lt hcZ
  rw [cnt_mem, hZk] at hZsplit
  have hZleft : cnt (fun x => x ∈ Z ∧ x.val < c.val) = cnt (fun x => x ∈ E.base c ∧ x.val < c.val) :=
    cnt_congr (fun x => ⟨fun ⟨h1, h2⟩ => ⟨(hZag x h2).mp h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(hZag x h2).mpr h1, h2⟩⟩)
  have hd1 : ∀ x : Fin n, (x ∈ U ∧ c.val < x.val) → ¬ x = cycSucc c := by
    intro x h1 h2
    rw [h2] at h1
    exact hU c hcU h1.1
  have hd2 : ∀ x : Fin n, ((x ∈ U ∧ c.val < x.val) ∨ x = cycSucc c) → ¬ (x ∈ Z ∧ c.val < x.val) := by
    intro x h1 h2
    rcases h1 with h1 | h1
    · exact Finset.disjoint_left.mp hZU h2.1 h1.1
    · rw [h1] at h2
      exact hZs h2.1
  have hd3 : ∀ x : Fin n, (x ∈ E.V ∧ c.val < x.val) → ¬ (x ∈ E.W ∧ c.val < x.val) :=
    fun x h1 h2 => E.not_W_of_V h1.1 h2.1
  have e1 : cnt (fun x => (x ∈ U ∧ c.val < x.val) ∨ x = cycSucc c) =
      cnt (fun x => x ∈ U ∧ c.val < x.val) + cnt (fun x => x = cycSucc c) := cnt_or hd1
  have e2 : cnt (fun x => ((x ∈ U ∧ c.val < x.val) ∨ x = cycSucc c) ∨ (x ∈ Z ∧ c.val < x.val)) =
      cnt (fun x => (x ∈ U ∧ c.val < x.val) ∨ x = cycSucc c) + cnt (fun x => x ∈ Z ∧ c.val < x.val) :=
    cnt_or hd2
  have e3 : cnt (fun x => (x ∈ E.V ∧ c.val < x.val) ∨ (x ∈ E.W ∧ c.val < x.val)) =
      cnt (fun x => x ∈ E.V ∧ c.val < x.val) + cnt (fun x => x ∈ E.W ∧ c.val < x.val) := cnt_or hd3
  have hmono : cnt (fun x => ((x ∈ U ∧ c.val < x.val) ∨ x = cycSucc c) ∨ (x ∈ Z ∧ c.val < x.val)) ≤
      cnt (fun x => (x ∈ E.V ∧ c.val < x.val) ∨ (x ∈ E.W ∧ c.val < x.val)) := by
    apply cnt_mono
    intro x hx
    rcases hx with (⟨hxU, hxc⟩ | hx) | ⟨hxZ, hxc⟩
    · rcases E.mem_V_or_W_or_D x with h | h | h
      · exact Or.inl ⟨h, hxc⟩
      · exact Or.inr ⟨h, hxc⟩
      · have := hmax x hxU h
        omega
    · rw [hx]
      rcases E.D_succ hcD with h | h
      · exact Or.inl ⟨h, by omega⟩
      · exact Or.inr ⟨h, by omega⟩
    · rcases Finset.mem_union.mp (hZsub hxZ) with h | h
      · exact Or.inl ⟨h, hxc⟩
      · exact Or.inr ⟨h, hxc⟩
  have h1 : cnt (fun x => x = cycSucc c) = 1 := cnt_eq_one _
  omega

/-! ### The count to the left of `c` -/

/-- Let `S` be one of the two ends, and let every element of `U ∩ [0, c]` lie in `S` or be an element of `D` whose left neighbour lies in
`S`. Then `|U ∩ [0, c]| ≤ |S ∩ [0, c]|`. -/
theorem left_count {U S : Finset (Fin n)} (hU : CycIndep U) {c : Fin n}
    (h : ∀ x ∈ U, x.val ≤ c.val → x ∈ S ∨ (E.InD x ∧ x ∉ S ∧ cycPred x ∈ S)) :
    cnt (fun x => x ∈ U ∧ x.val ≤ c.val) ≤ cnt (fun x => x ∈ S ∧ x.val ≤ c.val) := by
  classical
  refine cnt_le_of_inj (fun x => if x ∈ S then x else cycPred x) ?_ ?_
  · rintro x ⟨hxU, hxc⟩
    rcases h x hxU hxc with h1 | ⟨h1, h2, h3⟩
    · show (if x ∈ S then x else cycPred x) ∈ S ∧ (if x ∈ S then x else cycPred x).val ≤ c.val
      rw [ite_eq_left h1]
      exact ⟨h1, hxc⟩
    · show (if x ∈ S then x else cycPred x) ∈ S ∧ (if x ∈ S then x else cycPred x).val ≤ c.val
      rw [ite_eq_right h2, cycPred_val_of_pos (E.val_pos_of_not_V h1.1)]
      exact ⟨h3, by omega⟩
  · rintro x y ⟨hxU, hxc⟩ ⟨hyU, hyc⟩ hxy
    have hxy' : (if x ∈ S then x else cycPred x) = (if y ∈ S then y else cycPred y) := hxy
    have adj : ∀ a b, a ∈ U → b ∈ U → a = cycPred b → False := fun a b ha hb hab =>
      hU a ha (by rw [hab, cycSucc_cycPred]; exact hb)
    rcases h x hxU hxc with h1 | ⟨-, h2, -⟩ <;> rcases h y hyU hyc with h3 | ⟨-, h4, -⟩
    · rwa [ite_eq_left h1, ite_eq_left h3] at hxy'
    · rw [ite_eq_left h1, ite_eq_right h4] at hxy'
      exact (adj x y hxU hyU hxy').elim
    · rw [ite_eq_right h2, ite_eq_left h3] at hxy'
      exact (adj y x hyU hxU hxy'.symm).elim
    · rw [ite_eq_right h2, ite_eq_right h4] at hxy'
      exact cycPred_injective hxy'

/-! ### Every vertex meets the long component -/

include E in
theorem meets_long {U : Finset (Fin n)} (hU : CycIndep U) (hUk : U.card = k) : ∃ x ∈ U, x.val < n - 2 * k + 2 := by
  by_contra hcon
  have hk : 0 < k := by
    rw [← E.cardV]
    exact Finset.card_pos.mpr ⟨E.z, E.z_mem⟩
  have hge : ∀ x ∈ U, n - 2 * k + 2 ≤ x.val := fun x hx => by
    by_contra h
    exact hcon ⟨x, hx, by omega⟩
  have h2k : 2 * k ≤ n := by
    have h1 := Finset.card_le_univ (E.V ∪ E.W)
    rw [Finset.card_union_of_disjoint E.disj, E.cardV, E.cardW, Fintype.card_fin] at h1
    omega
  have hle : U.card ≤ (Finset.range (k - 1)).card := by
    refine Finset.card_le_card_of_injOn (fun x => (x.val - (n - 2 * k + 2)) / 2) ?_ ?_
    · intro x hx
      have h1 := hge x hx
      have h2 := x.isLt
      show (x.val - (n - 2 * k + 2)) / 2 ∈ ((Finset.range (k - 1) : Finset ℕ) : Set ℕ)
      rw [Finset.mem_coe, Finset.mem_range]
      omega
    · intro x hx y hy hxy
      have hxy' : (x.val - (n - 2 * k + 2)) / 2 = (y.val - (n - 2 * k + 2)) / 2 := hxy
      have h1 := hge x hx
      have h2 := hge y hy
      have hx' : x ∈ U := hx
      have hy' : y ∈ U := hy
      by_contra hne
      have hne' : x.val ≠ y.val := fun e => hne (Fin.ext e)
      have h3 : y.val = x.val + 1 ∨ x.val = y.val + 1 := by omega
      rcases h3 with h3 | h3
      · have h4 : cycSucc x = y := Fin.ext (by rw [cycSucc_val_of_lt (by have := y.isLt; omega), h3])
        exact hU x hx' (h4 ▸ hy')
      · have h4 : cycSucc y = x := Fin.ext (by rw [cycSucc_val_of_lt (by have := x.isLt; omega), h3])
        exact hU y hy' (h4 ▸ hx')
  rw [hUk, Finset.card_range] at hle
  omega

/-! ### The key lemma -/

/-- **The key lemma for `stmt_long`**: if `U` is a vertex of `SG(n,k)` that meets `D`, then some element of `U ∩ D` is not blocked for
`U`. -/
theorem key {U : Finset (Fin n)} (hU : CycIndep U) (hUk : U.card = k) {c₀ : Fin n} (hc₀U : c₀ ∈ U)
    (hc₀D : E.InD c₀) : ∃ c ∈ U, E.InD c ∧ ¬ ∃ Z, E.Blocks Z U c := by
  classical
  by_contra hcon
  have hbl : ∀ c ∈ U, E.InD c → ∃ Z, E.Blocks Z U c := fun c hc hcD => by
    by_contra h
    exact hcon ⟨c, hc, hcD, h⟩
  -- an element of `U` in the long component
  obtain ⟨u, huU, hul⟩ := E.meets_long hU hUk
  -- a blocked element of type A excludes `V`, one of type B excludes `W`
  have hbase : ∀ c ∈ U, E.InD c → ∀ x ∈ U, x.val < c.val → x ∉ E.base c := fun c hc hcD x hx hxc => by
    obtain ⟨Z, hZ⟩ := hbl c hc hcD
    exact E.blocks_not_mem hZ hx hxc
  -- the last element of `U ∩ D`
  have hne : (U.filter (fun c => E.InD c)).Nonempty := ⟨c₀, Finset.mem_filter.mpr ⟨hc₀U, hc₀D⟩⟩
  obtain ⟨c, hcmem, hcmax⟩ := (U.filter (fun c => E.InD c)).exists_max_image (fun x => x.val) hne
  obtain ⟨hcU, hcD⟩ := Finset.mem_filter.mp hcmem
  have hmax : ∀ x ∈ U, E.InD x → x.val ≤ c.val := fun x hx hxD => hcmax x (Finset.mem_filter.mpr ⟨hx, hxD⟩)
  obtain ⟨Z, hZ⟩ := hbl c hcU hcD
  have hright := E.right_count hU hcU hcD hmax hZ
  have hUsplit := Edge.cnt_split_le U c
  rw [cnt_mem, hUk] at hUsplit
  have hucV : u.val < c.val := by
    have h1 := E.D_val hcD
    omega
  by_cases hA : cycSucc c ∈ E.V
  · -- type A: all elements of `U ∩ D` have type A
    rw [E.base_of_A hA] at hright
    have huV : u ∉ E.V := by
      have h1 := hbase c hcU hcD u huU hucV
      rwa [E.base_of_A hA] at h1
    have huW : u ∈ E.W := (E.long u hul).resolve_left huV
    have hleft : cnt (fun x => x ∈ U ∧ x.val ≤ c.val) ≤ cnt (fun x => x ∈ E.W ∧ x.val ≤ c.val) := by
      apply E.left_count hU
      intro x hxU hxc
      rcases E.mem_V_or_W_or_D x with h | h | h
      · exfalso
        rcases Nat.lt_or_ge x.val c.val with h1 | h1
        · have h2 := hbase c hcU hcD x hxU h1
          rw [E.base_of_A hA] at h2
          exact h2 h
        · rw [show x = c from Fin.ext (by omega)] at h
          exact hcD.1 h
      · exact Or.inl h
      · refine Or.inr ⟨h, h.2, ?_⟩
        rcases E.nbrs x h.1 h.2 with h1 | h1
        · exact h1.1
        · exfalso
          have h2 := hbase x hxU h u huU (by have := E.D_val h; omega)
          rw [E.base_of_B (E.not_V_of_W h1.2)] at h2
          exact h2 huW
    have hV := Edge.cnt_split_lt hcD.1
    rw [cnt_mem, E.cardV] at hV
    have hW := Edge.cnt_split_le E.W c
    rw [cnt_mem, E.cardW] at hW
    omega
  · -- type B: all elements of `U ∩ D` have type B
    rw [E.base_of_B hA] at hright
    have huW : u ∉ E.W := by
      have h1 := hbase c hcU hcD u huU hucV
      rwa [E.base_of_B hA] at h1
    have huV : u ∈ E.V := (E.long u hul).resolve_right huW
    have hleft : cnt (fun x => x ∈ U ∧ x.val ≤ c.val) ≤ cnt (fun x => x ∈ E.V ∧ x.val ≤ c.val) := by
      apply E.left_count hU
      intro x hxU hxc
      rcases E.mem_V_or_W_or_D x with h | h | h
      · exact Or.inl h
      · exfalso
        rcases Nat.lt_or_ge x.val c.val with h1 | h1
        · have h2 := hbase c hcU hcD x hxU h1
          rw [E.base_of_B hA] at h2
          exact h2 h
        · rw [show x = c from Fin.ext (by omega)] at h
          exact hcD.2 h
      · refine Or.inr ⟨h, h.1, ?_⟩
        rcases E.nbrs x h.1 h.2 with h1 | h1
        · exfalso
          have h2 := hbase x hxU h u huU (by have := E.D_val h; omega)
          rw [E.base_of_A h1.2] at h2
          exact h2 huV
        · exact h1.1
    have hW := Edge.cnt_split_lt hcD.2
    rw [cnt_mem, E.cardW] at hW
    have hV := Edge.cnt_split_le E.V c
    rw [cnt_mem, E.cardV] at hV
    omega

end LEdge

end SGCrit.Shape
