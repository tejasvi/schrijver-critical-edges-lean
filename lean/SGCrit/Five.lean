import SGCrit.Arc

/-!
# Theorem 1.2: five-chromatic Schrijver graphs (Section 5 of the note)

Let `n = 2k + 3` and let `VW` be an interlacing edge of `SG(n,k)`, so `D = Fin n \ (V ∪ W)` has three elements.
After a rotation (`colouring5`), `0 ∈ D` and `n - 1 ∉ D`, so `D = {0, a, b}` with `0 < a < b ≤ n - 2`
(`exists_norm`, `Norm5`). The arcs `(0, a)`, `(a, b)` and `(b, n)` (`arcSet`) are the components of
`C_n[V ∪ W]` (some of them may be empty), and every special edge agrees with `V` or with `W` on each of them
(`Norm5.classify`).

`Norm5.colorable` follows the proof of Theorem 1.2 in the note.
* If one of the three arcs is empty, `D` has one or two runs. If `D` is a single run (`D = {0, 1, 2}`), or has
  two runs and both nonempty arcs have odd length, then `{V, W}` is the only special edge and the basic colouring
  works (`basic_colouring`; the note cites [ST20, Proposition 21] in both cases). Otherwise `D` has two runs and
  both nonempty arcs have even length; flipping one of them gives the only special edge other than `{V, W}`, and
  Lemma 5.1 applies with `c` the run of one element.
* If all three arcs are nonempty (three runs of one element) and of even length, `V` is regular and Theorem 1.1
  applies. Otherwise exactly one arc has even length, flipping it gives the only special edge other than
  `{V, W}`, and Lemma 5.1 applies with `c` an element of `D` next to this arc. The note splits this case by the
  regularity of `V` and `W`. The split by the parities of the arcs is also exhaustive: it uses Theorem 1.1 only when
  all three arcs are even, and Lemma 5.1 otherwise, including some cases where `V` or `W` is regular. When neither
  end is regular, the two odd arcs are the note's `{w}` and `{v}`.

[ST20] is G. Simonyi and G. Tardos, *On 4-chromatic Schrijver graphs: their structure, non-3-colorability, and
critical edges*, Acta Math. Hungar. 161 (2020); as in the note, its results are numbered as in arXiv:1912.03724v1.

`colouring5 : stmt_colouring5` (with no named input) and `thm12 : stmt_thm12`.
-/

namespace SGCrit

variable {n k : ℕ}

/-- The role of an arc `lo < x < hi` with respect to a set `P` of positions (the arc that is flipped): it has no
element in `V ∪ W`, or it has odd length, or it agrees with `P` on `V ∪ W`, or with the complement of `P`. -/
def ArcRole (V W P : Finset (Fin n)) (lo hi : ℕ) : Prop :=
  (∀ x ∈ V ∪ W, x ∉ arcSet lo hi) ∨ (hi - lo - 1) % 2 = 1 ∨
  (∀ x ∈ V ∪ W, (x ∈ arcSet lo hi ↔ x ∈ P)) ∨ (∀ x ∈ V ∪ W, (x ∈ arcSet lo hi ↔ x ∉ P))

/-- A special edge whose left end agrees with `V` exactly outside one arc, or exactly on one arc, has left end
`V`, `W`, `flipL V W P` or `flipL W V P`, according to the role of the arc. -/
theorem of_arc {V W : SGVert n k} (hd : Disjoint V.1 W.1) {P : Finset (Fin n)} {lo hi : ℕ} (hhi : hi ≤ n)
    (hin : ∀ x : Fin n, lo < x.val → x.val < hi → x ∈ V.1 ∪ W.1) (hr : ArcRole V.1 W.1 P lo hi)
    {X' Y' : Finset (Fin n)} (hs : IsSpecialPair k V.1 W.1 X' Y') :
    ((∀ x ∈ V.1 ∪ W.1, ((x ∈ X' ↔ x ∈ V.1) ↔ x ∉ arcSet lo hi)) →
      X' = V.1 ∨ X' = W.1 ∨ X' = flipL V.1 W.1 P ∨ X' = flipL W.1 V.1 P) ∧
    ((∀ x ∈ V.1 ∪ W.1, ((x ∈ X' ↔ x ∈ V.1) ↔ x ∈ arcSet lo hi)) →
      X' = V.1 ∨ X' = W.1 ∨ X' = flipL V.1 W.1 P ∨ X' = flipL W.1 V.1 P) := by
  have hX' : X' ⊆ V.1 ∪ W.1 := hs.1
  have hXk : X'.card = k := hs.2.2.2.1
  rcases hr with he | ho | hP | hP
  · constructor
    · intro h
      exact Or.inl (eq_V_of hX' (fun x hx => (h x hx).mpr (he x hx)))
    · intro h
      exact Or.inr (Or.inl (eq_W_of hd hX' (fun x hx hagr => he x hx ((h x hx).mp hagr))))
  · constructor
    · intro h
      exact absurd hXk (card_ne_of_odd hd V.2.1 hhi ho hin hX' h)
    · intro h
      exact absurd hXk (card_ne_of_odd' hd W.2.1 hhi ho hin hX' h)
  · constructor
    · intro h
      exact Or.inr (Or.inr (Or.inl (eq_flip_of hd hX' (fun x hx => (h x hx).trans (not_congr (hP x hx))))))
    · intro h
      exact Or.inr (Or.inr (Or.inr (eq_flip'_of hd hX' (fun x hx => (h x hx).trans (hP x hx)))))
  · constructor
    · intro h
      exact Or.inr (Or.inr (Or.inr (eq_flip'_of hd hX'
        (fun x hx => (h x hx).trans ((not_congr (hP x hx)).trans Classical.not_not)))))
    · intro h
      exact Or.inr (Or.inr (Or.inl (eq_flip_of hd hX' (fun x hx => (h x hx).trans (hP x hx)))))

/-- The normalised setting of the proof of Theorem 1.2: `n = 2k + 3`, `VW` is an interlacing edge of `SG(n,k)`,
and `D = Fin n \ (V ∪ W) = {0, a, b}` with `0 < a < b ≤ n - 2`. -/
structure Norm5 (n k : ℕ) where
  /-- One end. -/
  V : SGVert n k
  /-- The other end. -/
  W : SGVert n k
  hn : n = 2 * k + 3
  hadj : (SG n k).Adj V W
  inter : Interlacing V.1 W.1
  /-- The second element of `D`. -/
  a : ℕ
  /-- The third element of `D`. -/
  b : ℕ
  ha : 0 < a
  hab : a < b
  hb : b + 2 ≤ n
  hD : ∀ x : Fin n, x ∉ V.1 ∪ W.1 ↔ (x.val = 0 ∨ x.val = a ∨ x.val = b)

namespace Norm5

variable (N : Norm5 n k)

theorem hd : Disjoint N.V.1 N.W.1 := N.hadj.2

theorem mem_VW {x : Fin n} : x ∈ N.V.1 ∪ N.W.1 ↔ ¬ (x.val = 0 ∨ x.val = N.a ∨ x.val = N.b) := by
  rw [← N.hD x, Classical.not_not]

theorem arc_in {lo hi : ℕ} (h : ∀ m : ℕ, lo < m → m < hi → ¬ (m = 0 ∨ m = N.a ∨ m = N.b)) :
    ∀ x : Fin n, lo < x.val → x.val < hi → x ∈ N.V.1 ∪ N.W.1 :=
  fun x h1 h2 => N.mem_VW.mpr (h x.val h1 h2)

theorem in1 : ∀ x : Fin n, 0 < x.val → x.val < N.a → x ∈ N.V.1 ∪ N.W.1 :=
  N.arc_in (fun m h1 h2 => by have := N.hab; omega)

theorem in2 : ∀ x : Fin n, N.a < x.val → x.val < N.b → x ∈ N.V.1 ∪ N.W.1 :=
  N.arc_in (fun m h1 h2 => by omega)

theorem in3 : ∀ x : Fin n, N.b < x.val → x.val < n → x ∈ N.V.1 ∪ N.W.1 :=
  N.arc_in (fun m h1 h2 => by have := N.hab; omega)

/-- Every special edge agrees with `V` everywhere, nowhere, or everywhere except on exactly one of the three arcs
`(0, a)`, `(a, b)`, `(b, n)` (in either sense). -/
theorem classify {X' Y' : Finset (Fin n)} (hs : IsSpecialPair k N.V.1 N.W.1 X' Y') :
    (∀ x ∈ N.V.1 ∪ N.W.1, (x ∈ X' ↔ x ∈ N.V.1)) ∨ (∀ x ∈ N.V.1 ∪ N.W.1, ¬ (x ∈ X' ↔ x ∈ N.V.1)) ∨
    (∀ x ∈ N.V.1 ∪ N.W.1, ((x ∈ X' ↔ x ∈ N.V.1) ↔ x ∉ arcSet 0 N.a)) ∨
    (∀ x ∈ N.V.1 ∪ N.W.1, ((x ∈ X' ↔ x ∈ N.V.1) ↔ x ∈ arcSet 0 N.a)) ∨
    (∀ x ∈ N.V.1 ∪ N.W.1, ((x ∈ X' ↔ x ∈ N.V.1) ↔ x ∉ arcSet N.a N.b)) ∨
    (∀ x ∈ N.V.1 ∪ N.W.1, ((x ∈ X' ↔ x ∈ N.V.1) ↔ x ∈ arcSet N.a N.b)) ∨
    (∀ x ∈ N.V.1 ∪ N.W.1, ((x ∈ X' ↔ x ∈ N.V.1) ↔ x ∉ arcSet N.b n)) ∨
    (∀ x ∈ N.V.1 ∪ N.W.1, ((x ∈ X' ↔ x ∈ N.V.1) ↔ x ∈ arcSet N.b n)) := by
  have hab := N.hab
  have hb := N.hb
  let x1 : Fin n := ⟨1, by omega⟩
  let x2 : Fin n := ⟨N.a + 1, by omega⟩
  let x3 : Fin n := ⟨N.b + 1, by omega⟩
  have c1 := agr_arc N.hd hs (lo := 0) (hi := N.a) N.in1 x1 rfl
  have c2 := agr_arc N.hd hs (lo := N.a) (hi := N.b) N.in2 x2 rfl
  have c3 := agr_arc N.hd hs (lo := N.b) (hi := n) N.in3 x3 rfl
  have key : ∀ x ∈ N.V.1 ∪ N.W.1, ((x ∈ X' ↔ x ∈ N.V.1) ↔
      (if x.val < N.a then (x1 ∈ X' ↔ x1 ∈ N.V.1)
        else if x.val < N.b then (x2 ∈ X' ↔ x2 ∈ N.V.1) else (x3 ∈ X' ↔ x3 ∈ N.V.1))) := by
    intro x hx
    have hxD := N.mem_VW.mp hx
    have hxn := x.isLt
    split_ifs with h1 h2
    · exact c1 x (by omega) h1
    · exact c2 x (by omega) h2
    · exact c3 x (by omega) hxn
  by_cases b1 : (x1 ∈ X' ↔ x1 ∈ N.V.1) <;> by_cases b2 : (x2 ∈ X' ↔ x2 ∈ N.V.1) <;>
    by_cases b3 : (x3 ∈ X' ↔ x3 ∈ N.V.1)
  · left
    intro x hx
    rw [key x hx]
    split_ifs <;> assumption
  · right; right; right; right; right; right; left
    intro x hx
    have hxD := N.mem_VW.mp hx
    rw [key x hx, mem_arcSet]
    split_ifs with h1 h2
    · exact iff_of_true b1 (by omega)
    · exact iff_of_true b2 (by omega)
    · exact iff_of_false b3 (by have := x.isLt; omega)
  · right; right; right; right; left
    intro x hx
    have hxD := N.mem_VW.mp hx
    rw [key x hx, mem_arcSet]
    split_ifs with h1 h2
    · exact iff_of_true b1 (by omega)
    · exact iff_of_false b2 (by omega)
    · exact iff_of_true b3 (by omega)
  · right; right; right; left
    intro x hx
    have hxD := N.mem_VW.mp hx
    rw [key x hx, mem_arcSet]
    split_ifs with h1 h2
    · exact iff_of_true b1 (by omega)
    · exact iff_of_false b2 (by omega)
    · exact iff_of_false b3 (by omega)
  · right; right; left
    intro x hx
    have hxD := N.mem_VW.mp hx
    rw [key x hx, mem_arcSet]
    split_ifs with h1 h2
    · exact iff_of_false b1 (by omega)
    · exact iff_of_true b2 (by omega)
    · exact iff_of_true b3 (by omega)
  · right; right; right; right; right; left
    intro x hx
    have hxD := N.mem_VW.mp hx
    rw [key x hx, mem_arcSet]
    split_ifs with h1 h2
    · exact iff_of_false b1 (by omega)
    · exact iff_of_true b2 (by omega)
    · exact iff_of_false b3 (by omega)
  · right; right; right; right; right; right; right
    intro x hx
    have hxD := N.mem_VW.mp hx
    rw [key x hx, mem_arcSet]
    split_ifs with h1 h2
    · exact iff_of_false b1 (by omega)
    · exact iff_of_false b2 (by omega)
    · exact iff_of_true b3 (by have := x.isLt; omega)
  · right; left
    intro x hx
    rw [key x hx]
    split_ifs <;> assumption

/-- If each of the three arcs has one of the four roles with respect to `P`, then every special edge has left
end `V`, `W`, `flipL V W P` or `flipL W V P`. -/
theorem only {P : Finset (Fin n)} (r1 : ArcRole N.V.1 N.W.1 P 0 N.a) (r2 : ArcRole N.V.1 N.W.1 P N.a N.b)
    (r3 : ArcRole N.V.1 N.W.1 P N.b n) {X' Y' : Finset (Fin n)} (hs : IsSpecialPair k N.V.1 N.W.1 X' Y') :
    X' = N.V.1 ∨ X' = N.W.1 ∨ X' = flipL N.V.1 N.W.1 P ∨ X' = flipL N.W.1 N.V.1 P := by
  have hab := N.hab
  have hb := N.hb
  have a1 := of_arc N.hd (by omega) N.in1 r1 hs
  have a2 := of_arc N.hd (by omega) N.in2 r2 hs
  have a3 := of_arc N.hd le_rfl N.in3 r3 hs
  rcases N.classify hs with h | h | h | h | h | h | h | h
  · exact Or.inl (eq_V_of hs.1 h)
  · exact Or.inr (Or.inl (eq_W_of N.hd hs.1 h))
  · exact a1.1 h
  · exact a1.2 h
  · exact a2.1 h
  · exact a2.2 h
  · exact a3.1 h
  · exact a3.2 h

theorem four (M : Norm5 n k) : n - 2 * k + 1 = 4 := by
  have := M.hn
  omega

/-- The basic colouring, when `{V, W}` is the only special edge. -/
theorem basic (honly : ∀ X' Y' : Finset (Fin n), IsSpecialPair k N.V.1 N.W.1 X' Y' → X' = N.V.1 ∨ X' = N.W.1) :
    ((SG n k).deleteEdges {s(N.V, N.W)}).Colorable 4 := by
  rw [← N.four]
  refine basic_colouring N.V N.W N.hadj ?_
  intro X' Y' hs
  rcases honly X' Y' hs with h | h
  · subst h
    exact Or.inl ⟨rfl, (right_unique N.hd (vw_special N.hd) hs).symm⟩
  · subst h
    exact Or.inr ⟨rfl, (right_unique N.hd (vw_special N.hd).symm hs).symm⟩

/-- Lemma 5.1 for the edge obtained by flipping `P`, with `c ∈ D` whose two neighbours lie in `V ∪ W`, one of them
in `P` and the other one outside `P`. -/
theorem app51 {P : Finset (Fin n)}
    (hflip : IsSpecialPair k N.V.1 N.W.1 (flipL N.V.1 N.W.1 P) (flipL N.W.1 N.V.1 P))
    (honly : ∀ X' Y' : Finset (Fin n), IsSpecialPair k N.V.1 N.W.1 X' Y' →
      X' = N.V.1 ∨ X' = N.W.1 ∨ X' = flipL N.V.1 N.W.1 P ∨ X' = flipL N.W.1 N.V.1 P)
    (c : Fin n) (hc : c ∉ N.V.1 ∪ N.W.1) (hp : cycPred c ∈ N.V.1 ∪ N.W.1) (hq : cycSucc c ∈ N.V.1 ∪ N.W.1)
    (hPpq : cycPred c ∈ P ↔ cycSucc c ∉ P) :
    ((SG n k).deleteEdges {s(N.V, N.W)}).Colorable 4 := by
  have hn3 : 3 ≤ n := by have := N.hb; have := N.hab; omega
  rw [← N.four]
  have halt := N.inter.alt_nbr hn3 hc hq
  have hcV : c ∉ N.V.1 := fun h => hc (Finset.mem_union_left _ h)
  have hcW : c ∉ N.W.1 := fun h => hc (Finset.mem_union_right _ h)
  have hsame : cycPred c ∈ flipL N.V.1 N.W.1 P ↔ cycSucc c ∈ flipL N.V.1 N.W.1 P := by
    have f1 : cycPred c ∈ N.V.1 ∨ cycPred c ∈ N.W.1 := Finset.mem_union.mp hp
    have f2 : cycSucc c ∈ N.V.1 ∨ cycSucc c ∈ N.W.1 := Finset.mem_union.mp hq
    have f3 : ¬ (cycPred c ∈ N.V.1 ∧ cycPred c ∈ N.W.1) := fun h => Finset.disjoint_left.mp N.hd h.1 h.2
    have f4 : ¬ (cycSucc c ∈ N.V.1 ∧ cycSucc c ∈ N.W.1) := fun h => Finset.disjoint_left.mp N.hd h.1 h.2
    rw [mem_flipL, mem_flipL]
    tauto
  have hpairs : ∀ X' Y' : Finset (Fin n), IsSpecialPair k N.V.1 N.W.1 X' Y' →
      (X' = N.V.1 ∧ Y' = N.W.1) ∨ (X' = N.W.1 ∧ Y' = N.V.1) ∨
      (X' = flipL N.V.1 N.W.1 P ∧ Y' = flipL N.W.1 N.V.1 P) ∨
      (X' = flipL N.W.1 N.V.1 P ∧ Y' = flipL N.V.1 N.W.1 P) :=
    fun X' Y' hs => pair_of_left N.hd hflip hs (honly X' Y' hs)
  have hpred : ∀ x : Fin n, cycSucc x = c → x = cycPred c := fun x hx => by rw [← hx, cycPred_cycSucc]
  by_cases hin : cycPred c ∈ flipL N.V.1 N.W.1 P
  · -- both neighbours of `c` lie in `flipL V W P`: Lemma 5.1 with the two ends exchanged
    refine lemma51 n k N.V N.W (flipL N.W.1 N.V.1 P) (flipL N.V.1 N.W.1 P) c N.hadj hflip.symm ?_ hcV hcW
      (fun x hx => by rw [hpred x hx]; exact hin) (hsame.mp hin)
    intro X' Y' hs
    rcases hpairs X' Y' hs with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
  · -- both neighbours of `c` lie in `flipL W V P`
    have hY : ∀ x, x ∈ N.V.1 ∪ N.W.1 → x ∉ flipL N.V.1 N.W.1 P → x ∈ flipL N.W.1 N.V.1 P := fun x h1 h2 =>
      (hflip.mem_right N.V.2.1 N.W.2.1 N.hd).mpr ⟨h1, h2⟩
    exact lemma51 n k N.V N.W (flipL N.V.1 N.W.1 P) (flipL N.W.1 N.V.1 P) c N.hadj hflip hpairs hcV hcW
      (fun x hx => by rw [hpred x hx]; exact hY _ hp hin) (hY _ hq (fun h => hin (hsame.mpr h)))

/-- When the three arcs have length at least `2`, `V` is regular. -/
theorem regular (ha3 : 3 ≤ N.a) (hab3 : N.a + 3 ≤ N.b) (hb3 : N.b + 3 ≤ n) : IsRegular N.V.1 := by
  have hn3 : 3 ≤ n := by omega
  have cons : ∀ x : Fin n, x ∈ N.V.1 ∪ N.W.1 → cycSucc x ∈ N.V.1 ∪ N.W.1 →
      x ∈ N.V.1 ∨ cycSucc x ∈ N.V.1 := by
    intro x hx hx'
    by_cases hxV : x ∈ N.V.1
    · exact Or.inl hxV
    · right
      have hxW : x ∈ N.W.1 := by
        rcases Finset.mem_union.mp hx with h | h
        · exact absurd h hxV
        · exact h
      rcases Finset.mem_union.mp hx' with h | h
      · exact h
      · exact absurd h (N.W.2.2 x hxW)
  have across : ∀ x : Fin n, x ∉ N.V.1 ∪ N.W.1 → cycPred x ∈ N.V.1 ∪ N.W.1 → cycSucc x ∈ N.V.1 ∪ N.W.1 →
      cycPred x ∈ N.V.1 ∨ cycSucc x ∈ N.V.1 := by
    intro x hx hp hq
    have halt := N.inter.alt_nbr hn3 hx hq
    by_cases hpV : cycPred x ∈ N.V.1
    · exact Or.inl hpV
    · right
      have hpW : cycPred x ∈ N.W.1 := by
        rcases Finset.mem_union.mp hp with h | h
        · exact absurd h hpV
        · exact h
      exact halt.2 hpW
  intro i
  have hi := i.isLt
  have hab := N.hab
  have e1 : (cycSucc i).val = i.val + 1 ∨ (i.val + 1 = n ∧ (cycSucc i).val = 0) := by
    by_cases h : i.val + 1 < n
    · exact Or.inl (cycSucc_val_of_lt h)
    · exact Or.inr ⟨by omega, cycSucc_val_of_eq (by omega)⟩
  have e2 : (cycSucc (cycSucc i)).val = (cycSucc i).val + 1 ∨
      ((cycSucc i).val + 1 = n ∧ (cycSucc (cycSucc i)).val = 0) := by
    have := (cycSucc i).isLt
    by_cases h : (cycSucc i).val + 1 < n
    · exact Or.inl (cycSucc_val_of_lt h)
    · exact Or.inr ⟨by omega, cycSucc_val_of_eq (by omega)⟩
  by_cases h0 : i ∈ N.V.1 ∪ N.W.1 <;> by_cases h1 : cycSucc i ∈ N.V.1 ∪ N.W.1
  · rcases cons i h0 h1 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · by_cases h2 : cycSucc (cycSucc i) ∈ N.V.1 ∪ N.W.1
    · have hp : cycPred (cycSucc i) ∈ N.V.1 ∪ N.W.1 := by
        rw [cycPred_cycSucc]
        exact h0
      rcases across (cycSucc i) h1 hp h2 with h | h
      · rw [cycPred_cycSucc] at h
        exact Or.inl h
      · exact Or.inr (Or.inr h)
    · exfalso
      have g1 := (N.hD _).mp h1
      have g2 := (N.hD _).mp h2
      omega
  · by_cases h2 : cycSucc (cycSucc i) ∈ N.V.1 ∪ N.W.1
    · rcases cons (cycSucc i) h1 h2 with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · exfalso
      have g0 := (N.hD _).mp h0
      have g2 := (N.hD _).mp h2
      omega
  · exfalso
    have g0 := (N.hD _).mp h0
    have g1 := (N.hD _).mp h1
    omega

theorem rEmpty {P : Finset (Fin n)} {lo hi : ℕ} (h : ∀ m : ℕ, lo < m → m < hi → (m = 0 ∨ m = N.a ∨ m = N.b)) :
    ArcRole N.V.1 N.W.1 P lo hi :=
  Or.inl (fun x hx hxA => N.mem_VW.mp hx (h x.val (mem_arcSet.mp hxA).1 (mem_arcSet.mp hxA).2))

theorem rOdd {P : Finset (Fin n)} {lo hi : ℕ} (h : (hi - lo - 1) % 2 = 1) : ArcRole N.V.1 N.W.1 P lo hi :=
  Or.inr (Or.inl h)

theorem rSelf {lo hi : ℕ} : ArcRole N.V.1 N.W.1 (arcSet lo hi) lo hi :=
  Or.inr (Or.inr (Or.inl (fun _ _ => Iff.rfl)))

theorem rCompl {lo hi lo' hi' : ℕ}
    (h : ∀ m : ℕ, m < n → ¬ (m = 0 ∨ m = N.a ∨ m = N.b) → ((lo < m ∧ m < hi) ↔ ¬ (lo' < m ∧ m < hi'))) :
    ArcRole N.V.1 N.W.1 (arcSet lo' hi') lo hi := by
  refine Or.inr (Or.inr (Or.inr (fun x hx => ?_)))
  simp only [mem_arcSet]
  exact h x.val x.isLt (N.mem_VW.mp hx)

theorem rAll {lo hi : ℕ} (h : ∀ m : ℕ, m < n → ¬ (m = 0 ∨ m = N.a ∨ m = N.b) → (lo < m ∧ m < hi)) :
    ArcRole N.V.1 N.W.1 ∅ lo hi := by
  refine Or.inr (Or.inr (Or.inr (fun x hx => ?_)))
  rw [mem_arcSet]
  exact iff_of_true (h x.val x.isLt (N.mem_VW.mp hx)) (Finset.notMem_empty x)

theorem only_basic {r1 : ArcRole N.V.1 N.W.1 ∅ 0 N.a} {r2 : ArcRole N.V.1 N.W.1 ∅ N.a N.b}
    {r3 : ArcRole N.V.1 N.W.1 ∅ N.b n} :
    ∀ X' Y' : Finset (Fin n), IsSpecialPair k N.V.1 N.W.1 X' Y' → X' = N.V.1 ∨ X' = N.W.1 := by
  intro X' Y' hs
  rcases N.only r1 r2 r3 hs with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · rw [flipL_empty] at h
    exact Or.inl h
  · rw [flipL_empty] at h
    exact Or.inr h

/-- Theorem 1.2, colouring part, in the normalised setting. -/
theorem colorable : ((SG n k).deleteEdges {s(N.V, N.W)}).Colorable 4 := by
  have hn := N.hn
  have ha := N.ha
  have hab := N.hab
  have hb := N.hb
  have mD : ∀ x : Fin n, (x.val = 0 ∨ x.val = N.a ∨ x.val = N.b) → x ∉ N.V.1 ∪ N.W.1 :=
    fun x h => (N.hD x).mpr h
  have mVW : ∀ x : Fin n, ¬ (x.val = 0 ∨ x.val = N.a ∨ x.val = N.b) → x ∈ N.V.1 ∪ N.W.1 :=
    fun x h => N.mem_VW.mpr h
  have hn0 : 0 < n := by omega
  -- the position `0` and its neighbours
  obtain ⟨z, hz0⟩ : ∃ z : Fin n, z.val = 0 := ⟨⟨0, hn0⟩, rfl⟩
  have hzp : (cycPred z).val = n - 1 := cycPred_val_of_zero hz0
  have hzs : (cycSucc z).val = 1 := by
    have := cycSucc_val_of_lt (i := z) (by omega)
    omega
  rcases Nat.lt_or_ge 1 N.a with ha2 | ha1
  · rcases Nat.lt_or_ge (N.a + 1) N.b with hb2 | hb1
    · -- three runs of one element
      by_cases e1 : (N.a - 0 - 1) % 2 = 1 <;> by_cases e2 : (N.b - N.a - 1) % 2 = 1
      · -- the arc `(b, n)` has even length
        refine N.app51 (P := arcSet N.b n)
          (flip_special N.hd le_rfl (by omega) N.in3 (fun x hx => mD x (by omega))
            (fun x hx => mD x (by have := x.isLt; omega)))
          (fun X' Y' hs => N.only (N.rOdd e1) (N.rOdd e2) N.rSelf hs) z (mD z (Or.inl hz0))
          (mVW _ (by omega)) (mVW _ (by omega)) ?_
        rw [mem_arcSet, mem_arcSet, hzp, hzs]
        omega
      · -- the arc `(a, b)` has even length
        obtain ⟨c, hc0⟩ : ∃ c : Fin n, c.val = N.a := ⟨⟨N.a, by omega⟩, rfl⟩
        have hcp : (cycPred c).val = N.a - 1 := by
          have := cycPred_val_of_pos (i := c) (by omega)
          omega
        have hcs : (cycSucc c).val = N.a + 1 := by
          have := cycSucc_val_of_lt (i := c) (by omega)
          omega
        refine N.app51 (P := arcSet N.a N.b)
          (flip_special N.hd (by omega) (by omega) N.in2 (fun x hx => mD x (by omega))
            (fun x hx => mD x (by omega)))
          (fun X' Y' hs => N.only (N.rOdd e1) N.rSelf (N.rOdd (by omega)) hs) c (mD c (Or.inr (Or.inl hc0)))
          (mVW _ (by omega)) (mVW _ (by omega)) ?_
        rw [mem_arcSet, mem_arcSet, hcp, hcs]
        omega
      · -- the arc `(0, a)` has even length
        refine N.app51 (P := arcSet 0 N.a)
          (flip_special N.hd (by omega) (by omega) N.in1 (fun x hx => mD x (by omega))
            (fun x hx => mD x (by omega)))
          (fun X' Y' hs => N.only N.rSelf (N.rOdd e2) (N.rOdd (by omega)) hs) z (mD z (Or.inl hz0))
          (mVW _ (by omega)) (mVW _ (by omega)) ?_
        rw [mem_arcSet, mem_arcSet, hzp, hzs]
        omega
      · -- all three arcs have even length: `V` is regular, and Theorem 1.1 applies
        have hreg := N.regular (by omega) (by omega) (by omega)
        have h := colouring n k N.V N.W hreg N.hadj
        rw [N.four] at h
        exact h
    · -- `D = {0} ∪ {a, a + 1}`: two runs
      by_cases e1 : (N.a - 0 - 1) % 2 = 1
      · -- both arcs have odd length: `{V, W}` is the only special edge
        exact N.basic (N.only_basic (r1 := N.rOdd e1) (r2 := N.rEmpty (fun m h1 h2 => by omega))
          (r3 := N.rOdd (by omega)))
      · -- both arcs have even length: flip `(b, n)`, and `c = 0`
        refine N.app51 (P := arcSet N.b n)
          (flip_special N.hd le_rfl (by omega) N.in3 (fun x hx => mD x (by omega))
            (fun x hx => mD x (by have := x.isLt; omega)))
          (fun X' Y' hs => N.only (N.rCompl (fun m hm hmD => by omega)) (N.rEmpty (fun m h1 h2 => by omega))
            N.rSelf hs) z (mD z (Or.inl hz0)) (mVW _ (by omega)) (mVW _ (by omega)) ?_
        rw [mem_arcSet, mem_arcSet, hzp, hzs]
        omega
  · rcases Nat.lt_or_ge 2 N.b with hb3 | hb2
    · -- `D = {0, 1} ∪ {b}`: two runs
      by_cases e2 : (N.b - N.a - 1) % 2 = 1
      · -- both arcs have odd length: `{V, W}` is the only special edge
        exact N.basic (N.only_basic (r1 := N.rEmpty (fun m h1 h2 => by omega)) (r2 := N.rOdd e2)
          (r3 := N.rOdd (by omega)))
      · -- both arcs have even length: flip `(b, n)`, and `c = b`
        obtain ⟨c, hc0⟩ : ∃ c : Fin n, c.val = N.b := ⟨⟨N.b, by omega⟩, rfl⟩
        have hcp : (cycPred c).val = N.b - 1 := by
          have := cycPred_val_of_pos (i := c) (by omega)
          omega
        have hcs : (cycSucc c).val = N.b + 1 := by
          have := cycSucc_val_of_lt (i := c) (by omega)
          omega
        refine N.app51 (P := arcSet N.b n)
          (flip_special N.hd le_rfl (by omega) N.in3 (fun x hx => mD x (by omega))
            (fun x hx => mD x (by have := x.isLt; omega)))
          (fun X' Y' hs => N.only (N.rEmpty (fun m h1 h2 => by omega)) (N.rCompl (fun m hm hmD => by omega))
            N.rSelf hs) c (mD c (Or.inr (Or.inr hc0))) (mVW _ (by omega)) (mVW _ (by omega)) ?_
        rw [mem_arcSet, mem_arcSet, hcp, hcs]
        omega
    · -- `D = {0, 1, 2}`: one run, `{V, W}` is the only special edge
      exact N.basic (N.only_basic (r1 := N.rEmpty (fun m h1 h2 => by omega))
        (r2 := N.rEmpty (fun m h1 h2 => by omega)) (r3 := N.rAll (fun m hm hmD => by omega)))

end Norm5

/-- If `0 ∈ D` and `n - 1 ∉ D`, then `D = {0, a, b}` with `0 < a < b ≤ n - 2`. -/
theorem exists_norm (hn : n = 2 * k + 3) (V W : SGVert n k) (hd : Disjoint V.1 W.1)
    (h0 : ∀ x : Fin n, x.val = 0 → x ∉ V.1 ∪ W.1) (hl : ∀ x : Fin n, x.val = n - 1 → x ∈ V.1 ∪ W.1) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ b + 2 ≤ n ∧
      ∀ x : Fin n, x ∉ V.1 ∪ W.1 ↔ (x.val = 0 ∨ x.val = a ∨ x.val = b) := by
  have hn0 : 0 < n := by omega
  obtain ⟨z, hz0⟩ : ∃ z : Fin n, z.val = 0 := ⟨⟨0, hn0⟩, rfl⟩
  have hDc : (V.1 ∪ W.1)ᶜ.card = 3 := by
    rw [Finset.card_compl, Finset.card_union_of_disjoint hd, V.2.1, W.2.1, Fintype.card_fin]
    omega
  have hz : z ∈ (V.1 ∪ W.1)ᶜ := Finset.mem_compl.mpr (h0 z hz0)
  obtain ⟨d, d', hne, heq⟩ := Finset.card_eq_two.mp
    (by have := Finset.card_erase_of_mem hz; omega : ((V.1 ∪ W.1)ᶜ.erase z).card = 2)
  have hdmem : d ∈ (V.1 ∪ W.1)ᶜ.erase z := by
    rw [heq]
    exact Finset.mem_insert_self _ _
  have hd'mem : d' ∈ (V.1 ∪ W.1)ᶜ.erase z := by
    rw [heq]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hmem : ∀ x : Fin n, x ∉ V.1 ∪ W.1 ↔ (x = z ∨ x = d ∨ x = d') := by
    intro x
    rw [← Finset.mem_compl]
    constructor
    · intro hx
      by_cases hxz : x = z
      · exact Or.inl hxz
      · have h1 : x ∈ (V.1 ∪ W.1)ᶜ.erase z := Finset.mem_erase.mpr ⟨hxz, hx⟩
        rw [heq, Finset.mem_insert, Finset.mem_singleton] at h1
        exact Or.inr h1
    · rintro (h | h | h)
      · rw [h]
        exact hz
      · rw [h]
        exact (Finset.mem_erase.mp hdmem).2
      · rw [h]
        exact (Finset.mem_erase.mp hd'mem).2
  have hdz : d ≠ z := (Finset.mem_erase.mp hdmem).1
  have hd'z : d' ≠ z := (Finset.mem_erase.mp hd'mem).1
  have hdl : d.val ≠ n - 1 := fun h => (hmem d).mpr (Or.inr (Or.inl rfl)) (hl d h)
  have hd'l : d'.val ≠ n - 1 := fun h => (hmem d').mpr (Or.inr (Or.inr rfl)) (hl d' h)
  have hdv : d.val ≠ 0 := fun h => hdz (Fin.ext (h.trans hz0.symm))
  have hd'v : d'.val ≠ 0 := fun h => hd'z (Fin.ext (h.trans hz0.symm))
  have hdd : d.val ≠ d'.val := fun h => hne (Fin.ext h)
  have hdn := d.isLt
  have hd'n := d'.isLt
  refine ⟨min d.val d'.val, max d.val d'.val, by omega, by omega, by omega, ?_⟩
  intro x
  rw [hmem x]
  have e1 : x = z ↔ x.val = 0 := by rw [Fin.ext_iff, hz0]
  have e2 : x = d ↔ x.val = d.val := Fin.ext_iff
  have e3 : x = d' ↔ x.val = d'.val := Fin.ext_iff
  rw [e1, e2, e3]
  omega

/-- Theorem 1.2, colouring part, when `n - 1 ∈ V ∪ W`: rotate the first element of `D` to `0`. -/
theorem colouring5_last (hn : n = 2 * k + 3) (V W : SGVert n k) (hadj : (SG n k).Adj V W)
    (hint : Interlacing V.1 W.1) (hl : ∀ x : Fin n, x.val = n - 1 → x ∈ V.1 ∪ W.1) :
    ((SG n k).deleteEdges {s(V, W)}).Colorable 4 := by
  have hDne : (V.1 ∪ W.1)ᶜ.Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Finset.card_union_of_disjoint hadj.2, V.2.1, W.2.1,
      Fintype.card_fin]
    omega
  obtain ⟨c, hcD, hcmin⟩ : ∃ c : Fin n, c ∉ V.1 ∪ W.1 ∧ ∀ y : Fin n, y ∉ V.1 ∪ W.1 → c.val ≤ y.val :=
    ⟨(V.1 ∪ W.1)ᶜ.min' hDne, Finset.mem_compl.mp (Finset.min'_mem _ hDne),
      fun y hy => Finset.min'_le _ _ (Finset.mem_compl.mpr hy)⟩
  have hcn := c.isLt
  have hr : n - c.val ≤ n := Nat.sub_le n c.val
  have hrr : n - (n - c.val) = c.val := by omega
  have hmem : ∀ x : Fin n,
      x ∈ (rotV (n - c.val) V).1 ∪ (rotV (n - c.val) W).1 ↔ rot c.val x ∈ V.1 ∪ W.1 := by
    intro x
    show x ∈ rotSet (n - c.val) V.1 ∪ rotSet (n - c.val) W.1 ↔ _
    rw [Finset.mem_union, Finset.mem_union, mem_rotSet_iff hr, mem_rotSet_iff hr, hrr]
  have h0 : ∀ x : Fin n, x.val = 0 → x ∉ (rotV (n - c.val) V).1 ∪ (rotV (n - c.val) W).1 := by
    intro x hx
    rw [hmem]
    have e : rot c.val x = c := by
      apply Fin.ext
      show (x.val + c.val) % n = c.val
      rw [hx, Nat.zero_add, Nat.mod_eq_of_lt hcn]
    rw [e]
    exact hcD
  have hl' : ∀ x : Fin n, x.val = n - 1 → x ∈ (rotV (n - c.val) V).1 ∪ (rotV (n - c.val) W).1 := by
    intro x hx
    rw [hmem]
    have hxn := x.isLt
    rcases Nat.eq_zero_or_pos c.val with hc0 | hc0
    · have e : rot c.val x = x := by
        apply Fin.ext
        show (x.val + c.val) % n = x.val
        rw [hc0, Nat.add_zero, Nat.mod_eq_of_lt hxn]
      rw [e]
      exact hl x hx
    · have e : (rot c.val x).val = c.val - 1 := by
        show (x.val + c.val) % n = c.val - 1
        rw [show x.val + c.val = (c.val - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      by_contra hno
      have := hcmin _ hno
      omega
  apply colorable_of_rot (n - c.val)
  obtain ⟨a, b, ha, hab, hb, hD⟩ := exists_norm hn (rotV (n - c.val) V) (rotV (n - c.val) W)
    (rotV_adj (n - c.val) hadj).2 h0 hl'
  exact Norm5.colorable ⟨rotV (n - c.val) V, rotV (n - c.val) W, hn, rotV_adj (n - c.val) hadj,
    hint.rotSet (n - c.val), a, b, ha, hab, hb, hD⟩

/-- Theorem 1.2, colouring part (with no named input). -/
theorem colouring5 : stmt_colouring5 := by
  intro k V W hadj hint
  obtain ⟨hVW, hdisj⟩ := hadj
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exfalso
      apply hVW
      apply Subtype.ext
      rw [Finset.card_eq_zero.mp (V.2.1.trans h0), Finset.card_eq_zero.mp (W.2.1.trans h0)]
    · exact h0
  obtain ⟨v, hv⟩ : V.1.Nonempty := Finset.card_pos.mp (by rw [V.2.1]; exact hk)
  have hvn := v.isLt
  apply colorable_of_rot (2 * k + 3 - 1 - v.val)
  refine colouring5_last rfl _ _ (rotV_adj _ ⟨hVW, hdisj⟩) (hint.rotSet _) ?_
  intro x hx
  have e : x = rot (2 * k + 3 - 1 - v.val) v := by
    apply Fin.ext
    show x.val = (v.val + (2 * k + 3 - 1 - v.val)) % (2 * k + 3)
    rw [show v.val + (2 * k + 3 - 1 - v.val) = 2 * k + 2 by omega, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [e, Finset.mem_union]
  exact Or.inl (rot_mem_rotSet.mpr hv)

/-- Theorem 1.2 relative to the named inputs `premise_LS (2k+3) k` and `premise_ST20 (2k+3) k`. -/
theorem thm12 : stmt_thm12 := by
  intro k _ hLS hST V W hadj
  constructor
  · intro hcrit
    by_contra hni
    exact hST V W hadj hni hcrit
  · intro hint
    have hcol := colouring5 k V W hadj hint
    have h4 : 2 * k + 3 - 2 * k + 1 = 4 := by omega
    rw [← h4] at hcol
    exact critical_of_colorable hLS hcol

end SGCrit
