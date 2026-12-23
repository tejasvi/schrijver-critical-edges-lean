import SGCrit.Spec4
import SGCrit.Arc

/-!
# The combinatorial part of Gale's lemma

Positions `Fin n` are marked `zero` or not, and the others carry a sign `pos`. A *break* is a position outside
`zero` whose previous position outside `zero` has the same sign. If a potential `h` never increases along the
positions outside `zero` and drops at every break, the breaks are at most as many as the range of `h`
(`card_breaks_le`). The positions outside `zero` that are not breaks alternate in sign (`alt_of_not_break`), and an
alternating set of at least `2k` positions contains an interlacing edge of `SG(n,k)` (`extract`).
-/

namespace SGCrit

section Breaks

variable {n : ℕ} (zero pos : Fin n → Prop)

/-- `j` is a break: `j` is not marked `zero`, and the previous position `i` not marked `zero` has the same sign. -/
def IsBreak (j : Fin n) : Prop :=
  ¬ zero j ∧ ∃ i : Fin n, ¬ zero i ∧ i < j ∧ (∀ l : Fin n, i < l → l < j → zero l) ∧ (pos i ↔ pos j)

variable {zero pos}

/-- If a potential `h` with values in `[L, U]` never increases along the positions outside `zero` and drops at every
break, there are at most `U - L` breaks. -/
theorem card_breaks_le [DecidablePred (IsBreak zero pos)] (h : Fin n → ℕ) (L U : ℕ)
    (hmono : ∀ i j : Fin n, ¬ zero i → ¬ zero j → i < j → h j ≤ h i)
    (hdrop : ∀ i j : Fin n, ¬ zero i → ¬ zero j → i < j → (∀ l : Fin n, i < l → l < j → zero l) →
      (pos i ↔ pos j) → h j + 1 ≤ h i)
    (hbd : ∀ j : Fin n, ¬ zero j → L ≤ h j ∧ h j ≤ U) :
    (Finset.univ.filter (IsBreak zero pos)).card ≤ U - L := by
  have aux : ∀ a b : Fin n, IsBreak zero pos a → IsBreak zero pos b → a < b → h b < h a := by
    intro a b ha hb hab
    obtain ⟨ha0, -⟩ := ha
    obtain ⟨hb0, i, hi0, hib, hbt, hs⟩ := hb
    have hai : a ≤ i := by
      by_contra hc
      exact ha0 (hbt a (not_le.1 hc) hab)
    have h1 := hdrop i b hi0 hb0 hib hbt hs
    rcases eq_or_lt_of_le hai with he | hlt
    · subst he
      omega
    · have h2 := hmono a i ha0 hi0 hlt
      omega
  have key : (Finset.univ.filter (IsBreak zero pos)).card ≤ (Finset.Ico L U).card := by
    apply Finset.card_le_card_of_injOn h
    · intro j hj
      have hj' : IsBreak zero pos j := by simpa using hj
      obtain ⟨hj0, i, hi0, hij, hbt, hs⟩ := hj'
      have h1 := hdrop i j hi0 hj0 hij hbt hs
      have h2 := hbd i hi0
      have h3 := hbd j hj0
      rw [Finset.mem_coe, Finset.mem_Ico]
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      have hb₁ : IsBreak zero pos j₁ := by simpa using hj₁
      have hb₂ : IsBreak zero pos j₂ := by simpa using hj₂
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := aux j₁ j₂ hb₁ hb₂ hlt
        omega
      · have := aux j₂ j₁ hb₂ hb₁ hgt
        omega
  rw [Nat.card_Ico] at key
  exact key

/-- Two positions `g < g'` outside `zero` such that `g'` is not a break and every position outside `zero` strictly
between them is a break have different signs. -/
theorem alt_of_not_break [DecidablePred zero] (g g' : Fin n) (hg : ¬ zero g) (hg' : ¬ zero g')
    (hg'b : ¬ IsBreak zero pos g') (hlt : g < g')
    (hmid : ∀ l : Fin n, g < l → l < g' → ¬ zero l → IsBreak zero pos l) :
    ¬ (pos g ↔ pos g') := by
  have claim : ∀ m : ℕ, ∀ l : Fin n, l.val = m → g ≤ l → l < g' → ¬ zero l → (pos l ↔ pos g) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro l hlm hgl hlg hl0
      rcases eq_or_lt_of_le hgl with he | hgl'
      · subst he
        exact Iff.rfl
      · obtain ⟨-, i, hi0, hil, hbt, hs⟩ := hmid l hgl' hlg hl0
        have hgi : g ≤ i := by
          by_contra hc
          exact hg (hbt g (not_le.1 hc) hgl')
        have him : i.val < m := by
          rw [← hlm]
          exact Fin.lt_def.1 hil
        have := ih i.val him i rfl hgi (hil.trans hlg) hi0
        exact hs.symm.trans this
  let S := Finset.univ.filter (fun l : Fin n => ¬ zero l ∧ l < g')
  have hgS : g ∈ S := by simp [S, hg, hlt]
  have hS : S.Nonempty := ⟨g, hgS⟩
  have hiS : S.max' hS ∈ S := S.max'_mem hS
  have hi0 : ¬ zero (S.max' hS) := (Finset.mem_filter.1 hiS).2.1
  have hig : S.max' hS < g' := (Finset.mem_filter.1 hiS).2.2
  have hgi : g ≤ S.max' hS := S.le_max' g hgS
  have hbt : ∀ l : Fin n, S.max' hS < l → l < g' → zero l := by
    intro l hil hlg
    by_contra hl0
    have hlS : l ∈ S := by simp [S, hl0, hlg]
    exact absurd hil (not_lt.2 (S.le_max' l hlS))
  have hci := claim (S.max' hS).val (S.max' hS) rfl hgi hig hi0
  intro hsame
  exact hg'b ⟨hg', S.max' hS, hi0, hig, hbt, hci.trans hsame⟩

end Breaks

section Extract

variable {n : ℕ}

/-- The cyclic distance from `i` to its successor is `1` (for `n ≥ 2`). -/
theorem fwd_cycSucc (hn : 2 ≤ n) (i : Fin n) : fwd i (cycSucc i) = 1 := by
  show ((i.val + 1) % n + n - i.val) % n = 1
  by_cases h : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt h]
    have e1 : i.val + 1 + n - i.val = n + 1 := by omega
    rw [e1, Nat.add_mod_left, Nat.mod_eq_of_lt (show 1 < n by omega)]
  · have hi : i.val + 1 = n := by have := i.isLt; omega
    rw [hi, Nat.mod_self]
    have e1 : 0 + n - i.val = 1 := by omega
    rw [e1, Nat.mod_eq_of_lt (show 1 < n by omega)]

/-- A set that interlaces with some set is independent in `C_n` (for `n ≥ 2`). -/
theorem cycIndep_of_interlacing (hn : 2 ≤ n) {X Y : Finset (Fin n)} (h : Interlacing X Y) : CycIndep X := by
  intro i hi hs
  have hne : i ≠ cycSucc i := by
    intro he
    have h1 := fwd_cycSucc hn i
    rw [← he] at h1
    have h2 : fwd i i = 0 := by
      show (i.val + n - i.val) % n = 0
      rw [Nat.add_sub_cancel_left, Nat.mod_self]
    omega
  obtain ⟨y, -, hy1, hy2⟩ := h.1 i hi (cycSucc i) hs hne
  rw [fwd_cycSucc hn i] at hy2
  omega

/-- Interlacing from an increasing sequence `a_0 < … < a_{2k-1}` whose two parity classes give `X` and `Y`: between
two elements of `X`, going forward along `C_n`, there is an element of `Y`. -/
theorem interlacing_of_alt {k : ℕ} (a : Fin (2 * k) → Fin n) (ha : StrictMono a) (δ : ℕ) (hδ : δ < 2)
    (X Y : Finset (Fin n)) (hX : ∀ x, x ∈ X ↔ ∃ t : Fin (2 * k), t.val % 2 = δ ∧ a t = x)
    (hY : ∀ y, y ∈ Y ↔ ∃ t : Fin (2 * k), t.val % 2 ≠ δ ∧ a t = y) :
    ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → ∃ y ∈ Y, 0 < fwd x y ∧ fwd x y < fwd x x' := by
  intro x hx x' hx' hne
  obtain ⟨t, ht, rfl⟩ := (hX x).1 hx
  obtain ⟨t', ht', rfl⟩ := (hX x').1 hx'
  have htt : t ≠ t' := fun h => hne (by rw [h])
  have hlt : ∀ u v : Fin (2 * k), u < v → (a u).val < (a v).val := fun u v huv => Fin.lt_def.1 (ha huv)
  have hn : ∀ u : Fin (2 * k), (a u).val < n := fun u => (a u).isLt
  rcases lt_or_gt_of_ne htt with h1 | h1
  · -- `t < t'`: take `s = t + 1`
    have h1' := Fin.lt_def.1 h1
    have hs : t.val + 1 < 2 * k := by have := t'.isLt; omega
    refine ⟨a ⟨t.val + 1, hs⟩, (hY _).2 ⟨⟨t.val + 1, hs⟩, by show (t.val + 1) % 2 ≠ δ; omega, rfl⟩, ?_⟩
    have e1 := hlt t ⟨t.val + 1, hs⟩ (Fin.lt_def.2 (by show t.val < t.val + 1; omega))
    have e2 := hlt ⟨t.val + 1, hs⟩ t' (Fin.lt_def.2 (by show t.val + 1 < t'.val; omega))
    rw [fwd_eq, fwd_eq]
    split_ifs <;> omega
  · have h1' := Fin.lt_def.1 h1
    by_cases hs : t.val + 1 < 2 * k
    · -- `t > t'` and `t + 1 < 2k`: take `s = t + 1`
      refine ⟨a ⟨t.val + 1, hs⟩, (hY _).2 ⟨⟨t.val + 1, hs⟩, by show (t.val + 1) % 2 ≠ δ; omega, rfl⟩, ?_⟩
      have e1 := hlt t ⟨t.val + 1, hs⟩ (Fin.lt_def.2 (by show t.val < t.val + 1; omega))
      have e2 := hlt t' t h1
      have e3 := hn ⟨t.val + 1, hs⟩
      rw [fwd_eq, fwd_eq]
      split_ifs <;> omega
    · -- `t = 2k - 1`: take `s = 0`
      have hk : 0 < 2 * k := by have := t.isLt; omega
      have htv : t.val + 1 = 2 * k := by have := t.isLt; omega
      have hδ1 : δ = 1 := by omega
      have ht'0 : 0 < t'.val := by omega
      refine ⟨a ⟨0, hk⟩, (hY _).2 ⟨⟨0, hk⟩, by show 0 % 2 ≠ δ; omega, rfl⟩, ?_⟩
      have e1 := hlt ⟨0, hk⟩ t' (Fin.lt_def.2 (by show 0 < t'.val; omega))
      have e2 := hlt t' t h1
      have e3 := hn t
      rw [fwd_eq, fwd_eq]
      split_ifs <;> omega

/-- An alternating set of at least `2k` positions contains an interlacing edge of `SG(n,k)`: if every two
consecutive elements of `G` have different signs, some interlacing edge `VW` has `V` positive and `W` not. -/
theorem extract {k : ℕ} (hk : 1 ≤ k) (pos : Fin n → Prop) (G : Finset (Fin n)) (hG : 2 * k ≤ G.card)
    (halt : ∀ g ∈ G, ∀ g' ∈ G, g < g' → (∀ l ∈ G, ¬ (g < l ∧ l < g')) → ¬ (pos g ↔ pos g')) :
    ∃ V W : SGVert n k, (SG n k).Adj V W ∧ Interlacing V.1 W.1 ∧ (∀ i ∈ V.1, i ∈ G ∧ pos i) ∧
      (∀ j ∈ W.1, j ∈ G ∧ ¬ pos j) := by
  classical
  have hn2 : 2 ≤ n := by
    have := Finset.card_le_univ G
    rw [Fintype.card_fin] at this
    omega
  let e := G.orderEmbOfFin (rfl : G.card = G.card)
  let a : Fin (2 * k) → Fin n := fun t => e (Fin.castLE hG t)
  have ha : StrictMono a := fun u v huv => e.strictMono (Fin.lt_def.2 (Fin.lt_def.1 huv))
  have hmem : ∀ t, a t ∈ G := fun t => G.orderEmbOfFin_mem rfl _
  -- consecutive terms have different signs
  have hcons : ∀ (t : ℕ) (h1 : t + 1 < 2 * k), ¬ (pos (a ⟨t, by omega⟩) ↔ pos (a ⟨t + 1, h1⟩)) := by
    intro t h1
    apply halt _ (hmem _) _ (hmem _) (ha (Fin.lt_def.2 (Nat.lt_succ_self t)))
    intro l hl hbt
    have hrange : l ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact hl
    obtain ⟨s, rfl⟩ := hrange
    have c1 : Fin.castLE hG ⟨t, by omega⟩ < s := e.lt_iff_lt.1 hbt.1
    have c2 : s < Fin.castLE hG ⟨t + 1, h1⟩ := e.lt_iff_lt.1 hbt.2
    rw [Fin.lt_def] at c1 c2
    simp only [Fin.val_castLE] at c1 c2
    omega
  -- the sign of `a t` is determined by the parity of `t`
  have hpar : ∀ (t : ℕ) (ht : t < 2 * k), (pos (a ⟨t, ht⟩) ↔ (pos (a ⟨0, by omega⟩) ↔ t % 2 = 0)) := by
    intro t
    induction t with
    | zero => intro ht; simp
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have h2 := hcons t ht
      have hc : (t + 1) % 2 = 0 ↔ ¬ (t % 2 = 0) := by
        constructor
        · intro h; omega
        · intro h; omega
      tauto
  -- the parity class of the positive terms
  let par : ℕ := if pos (a ⟨0, by omega⟩) then 0 else 1
  have hpar' : ∀ (t : ℕ) (ht : t < 2 * k), (pos (a ⟨t, ht⟩) ↔ t % 2 = par) := by
    intro t ht
    have h := hpar t ht
    by_cases h0 : pos (a ⟨0, by omega⟩)
    · have hp : par = 0 := ite_eq_left h0
      rw [hp]
      constructor
      · intro hx; exact (h.1 hx).1 h0
      · intro hx; exact h.2 ⟨fun _ => hx, fun _ => h0⟩
    · have hp : par = 1 := ite_eq_right h0
      rw [hp]
      constructor
      · intro hx
        have h3 := h.1 hx
        by_contra hc
        exact h0 (h3.2 (by omega))
      · intro hx
        exact h.2 ⟨fun h' => absurd h' h0, fun h' => absurd h' (by omega)⟩
  have hpar1 : par < 2 := by
    by_cases h0 : pos (a ⟨0, by omega⟩)
    · rw [show par = 0 from ite_eq_left h0]; omega
    · rw [show par = 1 from ite_eq_right h0]; omega
  -- the two parity classes
  let sel : ℕ → Finset (Fin n) := fun δ =>
    Finset.univ.image (fun u : Fin k => a ⟨(2 * u.val + δ) % (2 * k), Nat.mod_lt _ (by omega)⟩)
  have hsel : ∀ δ, δ < 2 → ∀ x, x ∈ sel δ ↔ ∃ t : Fin (2 * k), t.val % 2 = δ ∧ a t = x := by
    intro δ hδ x
    constructor
    · intro hx
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hx
      have hu := u.isLt
      refine ⟨⟨(2 * u.val + δ) % (2 * k), Nat.mod_lt _ (by omega)⟩, ?_, rfl⟩
      show (2 * u.val + δ) % (2 * k) % 2 = δ
      rw [Nat.mod_eq_of_lt (show 2 * u.val + δ < 2 * k by omega)]
      omega
    · rintro ⟨t, ht, rfl⟩
      have htl := t.isLt
      refine Finset.mem_image.2 ⟨⟨t.val / 2, by omega⟩, Finset.mem_univ _, ?_⟩
      refine congrArg a (Fin.ext ?_)
      show (2 * (t.val / 2) + δ) % (2 * k) = t.val
      rw [Nat.mod_eq_of_lt (show 2 * (t.val / 2) + δ < 2 * k by omega)]
      omega
  have hcard : ∀ δ, δ < 2 → (sel δ).card = k := by
    intro δ hδ
    rw [Finset.card_image_of_injective _ ?_, Finset.card_univ, Fintype.card_fin]
    intro u v huv
    have h1 := ha.injective huv
    rw [Fin.mk.injEq] at h1
    have hu := u.isLt
    have hv := v.isLt
    rw [Nat.mod_eq_of_lt (show 2 * u.val + δ < 2 * k by omega),
      Nat.mod_eq_of_lt (show 2 * v.val + δ < 2 * k by omega)] at h1
    exact Fin.ext (by omega)
  have hX := hsel par hpar1
  have hY : ∀ y, y ∈ sel (1 - par) ↔ ∃ t : Fin (2 * k), t.val % 2 ≠ par ∧ a t = y := by
    intro y
    rw [hsel (1 - par) (by omega)]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨t, by omega, rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨t, by omega, rfl⟩
  have hX' : ∀ x, x ∈ sel par ↔ ∃ t : Fin (2 * k), t.val % 2 ≠ 1 - par ∧ a t = x := by
    intro x
    rw [hX]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨t, by omega, rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨t, by omega, rfl⟩
  have hY' := hsel (1 - par) (by omega)
  have hint : Interlacing (sel par) (sel (1 - par)) :=
    ⟨interlacing_of_alt a ha par hpar1 _ _ hX hY, interlacing_of_alt a ha (1 - par) (by omega) _ _ hY' hX'⟩
  have hint' : Interlacing (sel (1 - par)) (sel par) := ⟨hint.2, hint.1⟩
  have hdisj : Disjoint (sel par) (sel (1 - par)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨t, ht, rfl⟩ := (hX x).1 hx
    obtain ⟨t', ht', he⟩ := (hY _).1 hx'
    have := ha.injective he
    rw [this] at ht'
    exact ht' ht
  let V : SGVert n k := ⟨sel par, hcard par hpar1, cycIndep_of_interlacing hn2 hint⟩
  let W : SGVert n k := ⟨sel (1 - par), hcard (1 - par) (by omega), cycIndep_of_interlacing hn2 hint'⟩
  refine ⟨V, W, ⟨?_, hdisj⟩, hint, ?_, ?_⟩
  · intro hVW
    have h2 : sel par = sel (1 - par) := congrArg Subtype.val hVW
    have hne : (sel par).Nonempty := by
      rw [← Finset.card_pos, hcard par hpar1]
      omega
    obtain ⟨x, hx⟩ := hne
    exact Finset.disjoint_left.1 hdisj hx (h2 ▸ hx)
  · intro i hi
    obtain ⟨t, ht, rfl⟩ := (hX i).1 hi
    exact ⟨hmem t, (hpar' t.val t.isLt).2 ht⟩
  · intro j hj
    obtain ⟨t, ht, rfl⟩ := (hY j).1 hj
    exact ⟨hmem t, fun hp => ht ((hpar' t.val t.isLt).1 hp)⟩

end Extract

end SGCrit
