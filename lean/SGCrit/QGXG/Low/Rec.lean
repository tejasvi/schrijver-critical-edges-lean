import SGCrit.QGXG.Low.Cochain
import SGCrit.QGXG.Low.Verts
import Mathlib.Tactic.Ring

/-!
# The chains `H(n,k)` and their support

Kaiser and Stehlík build the complex `QK(n,k)` of [KS17] from two copies of a ball, and the ball from a collar over
`QK(n-1,k)` and a copy of the ball of `(n-2,k-1)` ([KS17, Section 4]; Lemma 9.8 of the note describes the edges). Here this
recursion is used for chains modulo 2. With `Z(n,k)` the sum of `H(n,k)` and its image under the exchange of the colours,

* `H(2k,k)` is the single black vertex `O = {1, 3, …, 2k-1}`, for `k ≥ 0`; `H(1,0)` is the edge `(∅, ∅)`, and `H(n,0) = 0` for
  `n ≥ 2`;
* for `k ≥ 1`, `H(2k+1,k)` is the sum of the edges `(cl(E, 2k+1), O)`, `(O, E)` with `E = {2, 4, …, 2k}`, and the image of
  `H(2k-1,k-1)`;
* for `k ≥ 1` and `n ≥ 2k + 2`, `H(n,k)` is the sum of the prism over `Z(n-1,k)` (first the black vertices `A` move to
  `cl(A, n)`, then the white ones `B ∈ V(n-2,k)` to `cl(B, n-1)`) and the image of `H(n-2,k-1)`; the image of `(p, q)` is
  `(g_n(q), g'(p))`.

A chain is represented by the linear functional that sends a function `F` on pairs of lists to its sum over the chain:
`HF k d F` is the sum of `F` over `H(2k+d,k)`. `HF_supp`: for `k ≥ 1` and `n = 2k + d + 1` the pairs `(a, b)` of `H(n,k)`
satisfy `Ai`: both lists are nonempty, they have `n - 2k + 1` entries together, every black and every white entry form an
almost-interlacing pair in `C_n`, and the white entry contains `n` exactly when the black one contains `1` and `n - 1`.
-/

namespace SGCrit.QGXG.Low

/-! ### The two vertices of `SG(2k,k)` -/

/-- `O = {1, 3, …, 2k - 1}`. -/
def Od (k : ℕ) : Finset ℕ := (Finset.range k).image (fun i => 2 * i + 1)

/-- `E = {2, 4, …, 2k}`. -/
def Ev (k : ℕ) : Finset ℕ := (Finset.range k).image (fun i => 2 * i + 2)

theorem mem_Od {k z : ℕ} : z ∈ Od k ↔ ∃ i, i < k ∧ 2 * i + 1 = z := by simp [Od]

theorem mem_Ev {k z : ℕ} : z ∈ Ev k ↔ ∃ i, i < k ∧ 2 * i + 2 = z := by simp [Ev]

theorem Od_zero : Od 0 = ∅ := by simp [Od]

theorem isV_Od (k : ℕ) : IsV (2 * k) k (Od k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_Od.mp hz
    omega
  · unfold Od
    rw [Finset.card_image_of_injective _ (fun a b h => by
      have h' : 2 * a + 1 = 2 * b + 1 := h
      omega), Finset.card_range]
  · intro z hz hz1
    obtain ⟨i, hi, rfl⟩ := mem_Od.mp hz
    obtain ⟨j, hj, h⟩ := mem_Od.mp hz1
    omega
  · rintro ⟨h, -⟩
    obtain ⟨i, hi, h1⟩ := mem_Od.mp h
    omega

theorem isV_Ev (k : ℕ) : IsV (2 * k) k (Ev k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_Ev.mp hz
    omega
  · unfold Ev
    rw [Finset.card_image_of_injective _ (fun a b h => by
      have h' : 2 * a + 2 = 2 * b + 2 := h
      omega), Finset.card_range]
  · intro z hz hz1
    obtain ⟨i, hi, rfl⟩ := mem_Ev.mp hz
    obtain ⟨j, hj, h⟩ := mem_Ev.mp hz1
    omega
  · rintro ⟨-, h⟩
    obtain ⟨i, hi, h1⟩ := mem_Ev.mp h
    omega

theorem disj_Od_Ev (k : ℕ) : Disjoint (Od k) (Ev k) := by
  rw [Finset.disjoint_left]
  intro z hz hz1
  obtain ⟨i, hi, rfl⟩ := mem_Od.mp hz
  obtain ⟨j, hj, h⟩ := mem_Ev.mp hz1
  omega

theorem pair_Od_Ev (k : ℕ) : IsPair (2 * k + 2) (k + 1) (Od (k + 1)) (Ev (k + 1)) := by
  have e : 2 * (k + 1) = 2 * k + 2 := by omega
  have h1 := isV_Od (k + 1)
  have h2 := isV_Ev (k + 1)
  rw [e] at h1 h2
  exact ⟨h1, h2, disj_Od_Ev (k + 1)⟩

theorem shift_Od (k : ℕ) : shift (Od k) = Ev k := by
  ext z
  rw [mem_shift, mem_Ev]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i, hi, rfl⟩ := mem_Od.mp hy
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨2 * i + 1, mem_Od.mpr ⟨i, hi, rfl⟩, rfl⟩

theorem Ev_succ (k : ℕ) : Ev (k + 1) = insert (2 * k + 2) (Ev k) := by
  ext z
  rw [Finset.mem_insert, mem_Ev, mem_Ev]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases h : i = k
    · exact Or.inl (by rw [h])
    · exact Or.inr ⟨i, by omega, rfl⟩
  · rintro (h | ⟨i, hi, rfl⟩)
    · exact ⟨k, by omega, h.symm⟩
    · exact ⟨i, by omega, rfl⟩

theorem core_Ev (k : ℕ) : core (Ev (k + 1)) = Ev k := by
  rw [Ev_succ]
  refine core_insert (by omega) (fun z hz => ?_)
  obtain ⟨i, hi, rfl⟩ := mem_Ev.mp hz
  omega

theorem g_Od (k : ℕ) : g (2 * k + 3) (Od k) = cl (Ev (k + 1)) (2 * k + 3) := by
  have h : 2 * k + 1 ∉ Od k := fun h => by
    obtain ⟨i, hi, h1⟩ := mem_Od.mp h
    omega
  have e := g_top h
  rw [shift_Od] at e
  show g (2 * k + 1 + 2) (Od k) = insert (2 * k + 3) (core (Ev (k + 1)))
  rw [e, core_Ev]

theorem gw_Od (k : ℕ) : gw (2 * k) k (Od k) = Ev (k + 1) := by
  have h : 2 * k ∉ Od k := fun h => by
    obtain ⟨i, hi, h1⟩ := mem_Od.mp h
    omega
  rw [gw_pos (isV_Od k), g_top h, shift_Od, Ev_succ]

/-! ### The recursion -/

/-- The prism over the sphere of level `n - 1`, for `n = m + 3`, acting on functions. -/
noncomputable def PF (m K : ℕ) (F : Fn (Finset ℕ)) : Fn (Finset ℕ) := pp (al m) (be m K) F

/-- The map `(p, q) ↦ (g_n(q), g'(p))` from the ball of level `n - 2`, for `n = m + 3`, acting on functions. -/
noncomputable def GF (m k : ℕ) (F : Fn (Finset ℕ)) : Fn (Finset ℕ) := fun p q => F (q.map (g (m + 3))) (p.map (gw m k))

/-- The sums over `H(d, 0)`. -/
def HF0 : ℕ → Fn (Finset ℕ) → ZMod 2
  | 0, F => F [∅] []
  | 1, F => F [∅] [∅]
  | _ + 2, _ => 0

/-- The sums over `H(2(k+1)+d, k+1)`, from the sums `prev d` over `H(2k+d, k)`. -/
noncomputable def HFs (k : ℕ) (prev : ℕ → Fn (Finset ℕ) → ZMod 2) : ℕ → Fn (Finset ℕ) → ZMod 2
  | 0, F => F [Od (k + 1)] []
  | 1, F => F [cl (Ev (k + 1)) (2 * k + 3)] [Od (k + 1)] + F [Od (k + 1)] [Ev (k + 1)] + prev 1 (GF (2 * k) k F)
  | d + 2, F => HFs k prev (d + 1) (PF (2 * k + d + 1) (k + 1) F) + HFs k prev (d + 1) (sw (PF (2 * k + d + 1) (k + 1) F)) +
      prev (d + 2) (GF (2 * k + d + 1) k F)

/-- `HF k d F` is the sum of `F` over the chain `H(2k+d, k)`. -/
noncomputable def HF : ℕ → ℕ → Fn (Finset ℕ) → ZMod 2
  | 0 => HF0
  | k + 1 => HFs k (HF k)

theorem HF_succ_one (k : ℕ) (F : Fn (Finset ℕ)) : HF (k + 1) 1 F =
    F [cl (Ev (k + 1)) (2 * k + 3)] [Od (k + 1)] + F [Od (k + 1)] [Ev (k + 1)] + HF k 1 (GF (2 * k) k F) := rfl

theorem HF_succ_step (k d : ℕ) (F : Fn (Finset ℕ)) : HF (k + 1) (d + 2) F =
    HF (k + 1) (d + 1) (PF (2 * k + d + 1) (k + 1) F) + HF (k + 1) (d + 1) (sw (PF (2 * k + d + 1) (k + 1) F)) +
      HF k (d + 2) (GF (2 * k + d + 1) k F) := rfl

theorem HF_zero (k : ℕ) (F : Fn (Finset ℕ)) : HF k 0 F = F [Od k] [] := by
  cases k with
  | zero =>
    rw [Od_zero]
    rfl
  | succ k => rfl

/-- The sum over a chain is additive. -/
theorem HF_add : ∀ (k d : ℕ) (F G : Fn (Finset ℕ)), HF k d (fun a b => F a b + G a b) = HF k d F + HF k d G
  | 0, 0, _, _ => rfl
  | 0, 1, _, _ => rfl
  | 0, _ + 2, _, _ => (add_zero (0 : ZMod 2)).symm
  | _ + 1, 0, _, _ => rfl
  | k + 1, 1, F, G => by
    have h := HF_add k 1 (GF (2 * k) k F) (GF (2 * k) k G)
    have e : GF (2 * k) k (fun a b => F a b + G a b) = fun a b => GF (2 * k) k F a b + GF (2 * k) k G a b := rfl
    rw [HF_succ_one, HF_succ_one, HF_succ_one, e, h]
    ring
  | k + 1, d + 2, F, G => by
    have h1 := HF_add (k + 1) (d + 1) (PF (2 * k + d + 1) (k + 1) F) (PF (2 * k + d + 1) (k + 1) G)
    have h2 := HF_add (k + 1) (d + 1) (sw (PF (2 * k + d + 1) (k + 1) F)) (sw (PF (2 * k + d + 1) (k + 1) G))
    have h3 := HF_add k (d + 2) (GF (2 * k + d + 1) k F) (GF (2 * k + d + 1) k G)
    have e1 : PF (2 * k + d + 1) (k + 1) (fun a b => F a b + G a b) =
        fun a b => PF (2 * k + d + 1) (k + 1) F a b + PF (2 * k + d + 1) (k + 1) G a b := pp_add _ _ F G
    have e2 : sw (fun a b => PF (2 * k + d + 1) (k + 1) F a b + PF (2 * k + d + 1) (k + 1) G a b) =
        fun a b => sw (PF (2 * k + d + 1) (k + 1) F) a b + sw (PF (2 * k + d + 1) (k + 1) G) a b := rfl
    have e3 : GF (2 * k + d + 1) k (fun a b => F a b + G a b) =
        fun a b => GF (2 * k + d + 1) k F a b + GF (2 * k + d + 1) k G a b := rfl
    rw [HF_succ_step, HF_succ_step, HF_succ_step, e1, e2, e3, h1, h2, h3]
    ring
  termination_by k d => (k, d)

/-! ### The support -/

/-- A property of the pairs of lists that occur in the chain of level `n = m + 1`: both lists are nonempty, they have
`n - 2k + 1` entries together, every black and every white entry form an almost-interlacing pair in `C_n`, and the white entry
contains `n` exactly when the black one contains `1` and `n - 1`. -/
def Ai (m k : ℕ) (a b : List (Finset ℕ)) : Prop :=
  a ≠ [] ∧ b ≠ [] ∧ a.length + b.length + 2 * k = m + 2 ∧
    ∀ x ∈ a, ∀ y ∈ b, AlmostInter (m + 1) k x y ∧ (m + 1 ∈ y ↔ 1 ∈ x ∧ m ∈ x)

theorem PF_zero {m K : ℕ} (hK : 1 ≤ K) (hm : 2 * K + 1 ≤ m + 2) {F : Fn (Finset ℕ)}
    (hF : ∀ a b, Ai (m + 2) K a b → F a b = 0) {a b : List (Finset ℕ)} (ha : a ≠ []) (hb : b ≠ [])
    (hl : a.length + b.length + 2 * K = m + 3) (hab : ∀ x ∈ a, ∀ y ∈ b, AlmostInter (m + 2) K x y) : PF m K F a b = 0 := by
  have h1 : pl (al m) a (fun t => F t b) = 0 := by
    apply pl_eq_zero
    intro t ht hx
    apply hF
    refine ⟨fun e => ?_, hb, by omega, ?_⟩
    · rw [e] at ht
      simp at ht
    · intro z hz y hy
      rcases hx z hz with h | ⟨x, h, rfl⟩
      · exact up_pair (hab z h y hy)
      · exact al_pair hK hm (hab x h y hy)
  have h2 : pl (be m K) b (fun t => F (a.map (al m)) t) = 0 := by
    apply pl_eq_zero
    intro t ht hy
    apply hF
    refine ⟨fun e => ha (List.map_eq_nil_iff.mp e), fun e => ?_, by rw [List.length_map]; omega, ?_⟩
    · rw [e] at ht
      simp at ht
    · intro z hz w hw
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      rcases hy w hw with h | ⟨y, h, rfl⟩
      · exact al_pair hK hm (hab x hx w h)
      · exact al_be_pair hK hm (hab x hx y h)
  show pl (al m) a (fun t => F t b) + pl (be m K) b (fun t => F (a.map (al m)) t) = 0
  rw [h1, h2, add_zero]

theorem GF_zero {m k : ℕ} (hk : 1 ≤ k) (hm : 2 * k ≤ m) {F : Fn (Finset ℕ)}
    (hF : ∀ a b, Ai (m + 2) (k + 1) a b → F a b = 0) {p q : List (Finset ℕ)} (h : Ai m k p q) : GF m k F p q = 0 := by
  obtain ⟨hp, hq, hl, hpq⟩ := h
  show F (q.map (g (m + 3))) (p.map (gw m k)) = 0
  apply hF
  refine ⟨fun e => hq (List.map_eq_nil_iff.mp e), fun e => hp (List.map_eq_nil_iff.mp e), ?_, ?_⟩
  · rw [List.length_map, List.length_map]
    omega
  · intro z hz w hw
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    exact inner_pair hk hm (hpq x hx y hy).1 (hpq x hx y hy).2

theorem ai_single {k : ℕ} {x y : Finset ℕ} (hp : IsPair (2 * k + 3) (k + 1) x y) (hy : 2 * k + 3 ∉ y)
    (hx : ¬ (1 ∈ x ∧ 2 * k + 2 ∈ x)) : Ai (2 * k + 2) (k + 1) [x] [y] := by
  refine ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, ?_, ?_⟩
  · show 1 + 1 + 2 * (k + 1) = 2 * k + 2 + 2
    omega
  · intro z hz w hw
    rw [List.mem_singleton.mp hz, List.mem_singleton.mp hw]
    have e : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    refine ⟨?_, fun h => absurd h hy, fun h => absurd h hx⟩
    rw [← e] at hp
    have h := almostInter_odd (k := k + 1) (by omega) hp
    rw [e] at h
    exact h

/-- **The support of the chains.** A function that vanishes on the pairs of lists with the property `Ai` has sum `0` over
`H(n,k)`, `n = 2k + d + 1`, `k ≥ 1`. -/
theorem HF_supp : ∀ (k d : ℕ) (F : Fn (Finset ℕ)), 1 ≤ k → (∀ a b, Ai (2 * k + d) k a b → F a b = 0) → HF k (d + 1) F = 0
  | 0, _, _, h, _ => absurd h (by omega)
  | k + 1, 0, F, _, hF => by
    have e : 2 * (k + 1) + 0 = 2 * k + 2 := by omega
    rw [e] at hF
    have hp := pair_Od_Ev k
    have h1 : F [cl (Ev (k + 1)) (2 * k + 3)] [Od (k + 1)] = 0 :=
      hF _ _ (ai_single (pair_cl (n := 2 * k + 2) (by omega) (by omega) ⟨hp.2.1, hp.1, hp.2.2.symm⟩) (not_top_of hp.1)
        (fun h => one_notMem_cl _ (by omega) _ h.1))
    have h2 : F [Od (k + 1)] [Ev (k + 1)] = 0 :=
      hF _ _ (ai_single ⟨hp.1.succ, hp.2.1.succ, hp.2.2⟩ (not_top_of hp.2.1) (fun h => hp.1.2.2.2 ⟨h.2, h.1⟩))
    have h3 : HF k 1 (GF (2 * k) k F) = 0 := by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        show F [g 3 ∅] [gw 0 0 ∅] = 0
        rw [gw_pos (isV_empty 0)]
        refine hF _ _ (ai_single (k := 0) ?_ ?_ ?_)
        · unfold IsPair IsV
          decide
        · decide
        · decide
      · exact HF_supp k 0 _ hk (fun p q h => GF_zero hk le_rfl hF h)
    show HF (k + 1) 1 F = 0
    rw [HF_succ_one, h1, h2, h3, add_zero, add_zero]
  | k + 1, d + 1, F, _, hF => by
    have e : 2 * (k + 1) + (d + 1) = 2 * k + d + 1 + 2 := by omega
    have e2 : 2 * (k + 1) + d + 1 = 2 * k + d + 1 + 2 := by omega
    rw [e] at hF
    have hz : ∀ a b, Ai (2 * (k + 1) + d) (k + 1) a b →
        PF (2 * k + d + 1) (k + 1) F a b = 0 ∧ PF (2 * k + d + 1) (k + 1) F b a = 0 := by
      rintro a b ⟨ha, hb, hl, hab⟩
      have hab' : ∀ x ∈ a, ∀ y ∈ b, AlmostInter (2 * k + d + 1 + 2) (k + 1) x y := fun x hx y hy => e2 ▸ (hab x hx y hy).1
      exact ⟨PF_zero (by omega) (by omega) hF ha hb (by omega) hab',
        PF_zero (by omega) (by omega) hF hb ha (by omega) (fun y hy x hx => almostInter_symm (hab' x hx y hy))⟩
    have h1 := HF_supp (k + 1) d (PF (2 * k + d + 1) (k + 1) F) (by omega) (fun a b h => (hz a b h).1)
    have h2 := HF_supp (k + 1) d (sw (PF (2 * k + d + 1) (k + 1) F)) (by omega) (fun a b h => (hz a b h).2)
    have h3 : HF k (d + 2) (GF (2 * k + d + 1) k F) = 0 := by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        rfl
      · exact HF_supp k (d + 1) _ hk (fun p q h => GF_zero hk (by omega) hF h)
    show HF (k + 1) (d + 2) F = 0
    rw [HF_succ_step, h1, h2, h3, add_zero, add_zero]
  termination_by k d => (k, d)

/-- Two functions that agree on the pairs of lists with the property `Ai` have the same sum. -/
theorem HF_congr_Ai {k d : ℕ} (hk : 1 ≤ k) {F G : Fn (Finset ℕ)} (h : ∀ a b, Ai (2 * k + d) k a b → F a b = G a b) :
    HF k (d + 1) F = HF k (d + 1) G := by
  have h1 : HF k (d + 1) (fun a b => F a b + G a b) = 0 := HF_supp k d _ hk (fun a b hab => by
    show F a b + G a b = 0
    rw [h a b hab, z2])
  rw [HF_add] at h1
  exact z2_eq h1

/-- Two functions that agree on the pairs of lists of vertices of `SG(n,k)`, `n = 2k + d + 1`, have the same sum. -/
theorem HF_congr {k d : ℕ} {F G : Fn (Finset ℕ)}
    (h : ∀ a b, (∀ x ∈ a, IsV (2 * k + d + 1) k x) → (∀ y ∈ b, IsV (2 * k + d + 1) k y) → F a b = G a b) :
    HF k (d + 1) F = HF k (d + 1) G := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    cases d with
    | zero =>
      have h1 : ∀ x ∈ [(∅ : Finset ℕ)], IsV (2 * 0 + 0 + 1) 0 x := fun x hx => by
        rw [List.mem_singleton.mp hx]
        exact isV_empty _
      exact h [∅] [∅] h1 h1
    | succ d => rfl
  · refine HF_congr_Ai hk (fun a b hab => ?_)
    obtain ⟨ha, hb, -, hp⟩ := hab
    obtain ⟨x0, hx0⟩ := List.exists_mem_of_ne_nil a ha
    obtain ⟨y0, hy0⟩ := List.exists_mem_of_ne_nil b hb
    exact h a b (fun x hx => (hp x hx y0 hy0).1.1.1) (fun y hy => (hp x0 hx0 y hy).1.1.2.1)

theorem HF_fzero (k d : ℕ) : HF k d (fun _ _ => 0) = 0 := by
  have h := HF_add k d (fun _ _ => 0) (fun _ _ => 0)
  rw [z2 (HF k d fun _ _ => 0)] at h
  simpa only [add_zero] using h

/-- A function that vanishes on the pairs of lists of vertices has sum `0`. -/
theorem HF_vzero {k d : ℕ} {F : Fn (Finset ℕ)}
    (h : ∀ a b, (∀ x ∈ a, IsV (2 * k + d + 1) k x) → (∀ y ∈ b, IsV (2 * k + d + 1) k y) → F a b = 0) :
    HF k (d + 1) F = 0 := by
  rw [HF_congr (G := fun _ _ => 0) h]
  exact HF_fzero k (d + 1)

end SGCrit.QGXG.Low
