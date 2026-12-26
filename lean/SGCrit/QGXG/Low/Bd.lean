import SGCrit.QGXG.Low.Rec

/-!
# The boundary of the chains `H(n,k)`

`HF_bd`: the boundary of `H(n,k)` is `Z(n-1,k)`, for `n ≥ 2k + 1`. For functions `F` that vanish on the pairs in which a list
has two equal adjacent entries this says `HF k (d+1) (dd F) = HF k d F + HF k d (sw F)`.

By the prism formula (`pp_dd`) the boundary of the prism over `Z(n-1,k)` is the sum of `Z(n-1,k)` and its image under the
vertex maps `al`, `be`. So the main point is `collar_image`: this image is the image of `Z(n-3,k-1)` under
`(p, q) ↦ (g_n(q), g'(p))`, which is the boundary of the image of `H(n-2,k-1)`. The part of `H(n-1,k)` that is a prism is mapped
to pairs of lists with two equal adjacent entries (`PF_pb`), and on the rest the maps agree (`GF_pb`).
-/

namespace SGCrit.QGXG.Low

variable {m k K : ℕ}

theorem GF_dd (m k : ℕ) (F : Fn (Finset ℕ)) : GF m k (dd F) = dd (GF m k F) := by
  funext p q
  show dl (q.map (g (m + 3))) (fun t => F t (p.map (gw m k))) + dl (p.map (gw m k)) (fun t => F (q.map (g (m + 3))) t) =
    dl p (fun t => F (q.map (g (m + 3))) (t.map (gw m k))) + dl q (fun t => F (t.map (g (m + 3))) (p.map (gw m k)))
  rw [dl_map (g (m + 3)) q (fun t => F t (p.map (gw m k))), dl_map (gw m k) p (fun t => F (q.map (g (m + 3))) t)]
  exact add_comm _ _

theorem Nd2.GF (m k : ℕ) {F : Fn (Finset ℕ)} (h : Nd2 F) : Nd2 (GF m k F) :=
  ⟨fun _ _ ha => h.2 _ _ (ha.map _), fun _ _ hb => h.1 _ _ (hb.map _)⟩

/-- On the image of the ball of level `n - 3` the maps of the steps `n - 1` and `n` give the map of the step `n`. -/
theorem GF_pb (F : Fn (Finset ℕ)) {p q : List (Finset ℕ)} (hp : ∀ x ∈ p, IsV (m + 1) k x) (hq : ∀ y ∈ q, IsV (m + 1) k y) :
    GF m k (pb (al (m + 1)) (be (m + 1) (k + 1)) F) p q = GF (m + 1) k F p q ∧
      GF m k (sw (pb (al (m + 1)) (be (m + 1) (k + 1)) F)) p q = sw (GF (m + 1) k F) p q := by
  have e1 : (q.map (g (m + 3))).map (al (m + 1)) = q.map (g (m + 4)) := by
    rw [List.map_map]
    exact List.map_congr_left (fun y hy => al_g (hq y hy))
  have e2 : (p.map (gw m k)).map (be (m + 1) (k + 1)) = p.map (gw (m + 1) k) := by
    rw [List.map_map]
    exact List.map_congr_left (fun x hx => be_gw (hp x hx))
  have e3 : (p.map (gw m k)).map (al (m + 1)) = p.map (g (m + 4)) := by
    rw [List.map_map]
    exact List.map_congr_left (fun x hx => al_gw (hp x hx))
  have e4 : (q.map (g (m + 3))).map (be (m + 1) (k + 1)) = q.map (gw (m + 1) k) := by
    rw [List.map_map]
    exact List.map_congr_left (fun y hy => be_g (hq y hy))
  constructor
  · show F ((q.map (g (m + 3))).map (al (m + 1))) ((p.map (gw m k)).map (be (m + 1) (k + 1))) =
      F (q.map (g (m + 4))) (p.map (gw (m + 1) k))
    rw [e1, e2]
  · show F ((p.map (gw m k)).map (al (m + 1))) ((q.map (g (m + 3))).map (be (m + 1) (k + 1))) =
      F (p.map (g (m + 4))) (q.map (gw (m + 1) k))
    rw [e3, e4]

/-- The prism of the step `n - 1` is mapped by the maps of the step `n` to pairs of lists with two equal adjacent entries. -/
theorem PF_pb (hK : 1 ≤ K) {F : Fn (Finset ℕ)} (hF : Nd2 F) {a b : List (Finset ℕ)} (ha : ∀ x ∈ a, IsV (m + 2) K x)
    (hb : ∀ y ∈ b, IsV (m + 2) K y) :
    PF m K (pb (al (m + 1)) (be (m + 1) K) F) a b = 0 ∧ PF m K (sw (pb (al (m + 1)) (be (m + 1) K) F)) a b = 0 := by
  have h1 := pl_deg (φ := al m) (σ := al (m + 1)) (l := a) (fun x hx => al_al (ha x hx))
    (fun s => F s (b.map (be (m + 1) K))) (fun s hs => hF.1 s _ hs)
  have h2 := pl_deg (φ := be m K) (σ := be (m + 1) K) (l := b) (fun y hy => be_be hK (hb y hy))
    (fun s => F ((a.map (al m)).map (al (m + 1))) s) (fun s hs => hF.2 _ s hs)
  have h3 := pl_deg (φ := al m) (σ := be (m + 1) K) (l := a) (fun x hx => be_al (ha x hx))
    (fun s => F (b.map (al (m + 1))) s) (fun s hs => hF.2 _ s hs)
  have h4 := pl_deg (φ := be m K) (σ := al (m + 1)) (l := b) (fun _ _ => al_be)
    (fun s => F s ((a.map (al m)).map (be (m + 1) K))) (fun s hs => hF.1 s _ hs)
  constructor
  · show pl (al m) a (fun t => F (t.map (al (m + 1))) (b.map (be (m + 1) K))) +
      pl (be m K) b (fun t => F ((a.map (al m)).map (al (m + 1))) (t.map (be (m + 1) K))) = 0
    rw [h1, h2, add_zero]
  · show pl (al m) a (fun t => F (b.map (al (m + 1))) (t.map (be (m + 1) K))) +
      pl (be m K) b (fun t => F (t.map (al (m + 1))) ((a.map (al m)).map (be (m + 1) K))) = 0
    rw [h3, h4, add_zero]

/-- `collar_image` for `n = 2k + 4`. -/
theorem collar_zero (k : ℕ) (F : Fn (Finset ℕ)) :
    HF (k + 1) 1 (pb (al (2 * k + 1)) (be (2 * k + 1) (k + 1)) F) +
      HF (k + 1) 1 (sw (pb (al (2 * k + 1)) (be (2 * k + 1) (k + 1)) F)) =
    HF k 1 (GF (2 * k + 1) k F) + HF k 1 (sw (GF (2 * k + 1) k F)) := by
  have g1 : HF k 1 (GF (2 * k) k (pb (al (2 * k + 1)) (be (2 * k + 1) (k + 1)) F)) = HF k 1 (GF (2 * k + 1) k F) :=
    HF_congr (d := 0) (fun p q hp hq => (GF_pb F hp hq).1)
  have g2 : HF k 1 (GF (2 * k) k (sw (pb (al (2 * k + 1)) (be (2 * k + 1) (k + 1)) F))) = HF k 1 (sw (GF (2 * k + 1) k F)) :=
    HF_congr (d := 0) (fun p q hp hq => (GF_pb F hp hq).2)
  have hp := pair_Od_Ev k
  have b1 : pb (al (2 * k + 1)) (be (2 * k + 1) (k + 1)) F [cl (Ev (k + 1)) (2 * k + 3)] [Od (k + 1)] =
      sw (pb (al (2 * k + 1)) (be (2 * k + 1) (k + 1)) F) [Od (k + 1)] [Ev (k + 1)] := by
    show F [al (2 * k + 1) (al (2 * k) (Ev (k + 1)))] [be (2 * k + 1) (k + 1) (Od (k + 1))] =
      F [al (2 * k + 1) (Ev (k + 1))] [be (2 * k + 1) (k + 1) (Od (k + 1))]
    rw [al_al hp.2.1]
  have b2 : pb (al (2 * k + 1)) (be (2 * k + 1) (k + 1)) F [Od (k + 1)] [Ev (k + 1)] =
      sw (pb (al (2 * k + 1)) (be (2 * k + 1) (k + 1)) F) [cl (Ev (k + 1)) (2 * k + 3)] [Od (k + 1)] := by
    show F [al (2 * k + 1) (Od (k + 1))] [be (2 * k + 1) (k + 1) (Ev (k + 1))] =
      F [al (2 * k + 1) (Od (k + 1))] [be (2 * k + 1) (k + 1) (al (2 * k) (Ev (k + 1)))]
    rw [be_al hp.2.1]
  rw [HF_succ_one, HF_succ_one, g1, g2]
  linear_combination b1 + b2 + (sw (pb (al (2 * k + 1)) (be (2 * k + 1) (k + 1)) F) [Od (k + 1)] [Ev (k + 1)] +
    sw (pb (al (2 * k + 1)) (be (2 * k + 1) (k + 1)) F) [cl (Ev (k + 1)) (2 * k + 3)] [Od (k + 1)]) * two_z

/-- `collar_image` for `n ≥ 2k + 5`. -/
theorem collar_succ (k d : ℕ) {F : Fn (Finset ℕ)} (hF : Nd2 F) :
    HF (k + 1) (d + 2) (pb (al (2 * k + d + 1 + 1)) (be (2 * k + d + 1 + 1) (k + 1)) F) +
      HF (k + 1) (d + 2) (sw (pb (al (2 * k + d + 1 + 1)) (be (2 * k + d + 1 + 1) (k + 1)) F)) =
    HF k (d + 2) (GF (2 * k + d + 1 + 1) k F) + HF k (d + 2) (sw (GF (2 * k + d + 1 + 1) k F)) := by
  have e : 2 * (k + 1) + d + 1 = 2 * k + d + 1 + 2 := by omega
  have g1 : HF k (d + 2) (GF (2 * k + d + 1) k (pb (al (2 * k + d + 1 + 1)) (be (2 * k + d + 1 + 1) (k + 1)) F)) =
      HF k (d + 2) (GF (2 * k + d + 1 + 1) k F) := HF_congr (d := d + 1) (fun p q hp hq => (GF_pb F hp hq).1)
  have g2 : HF k (d + 2) (GF (2 * k + d + 1) k (sw (pb (al (2 * k + d + 1 + 1)) (be (2 * k + d + 1 + 1) (k + 1)) F))) =
      HF k (d + 2) (sw (GF (2 * k + d + 1 + 1) k F)) := HF_congr (d := d + 1) (fun p q hp hq => (GF_pb F hp hq).2)
  have z : ∀ a b : List (Finset ℕ), (∀ x ∈ a, IsV (2 * (k + 1) + d + 1) (k + 1) x) →
      (∀ y ∈ b, IsV (2 * (k + 1) + d + 1) (k + 1) y) →
      PF (2 * k + d + 1) (k + 1) (pb (al (2 * k + d + 1 + 1)) (be (2 * k + d + 1 + 1) (k + 1)) F) a b = 0 ∧
        PF (2 * k + d + 1) (k + 1) (sw (pb (al (2 * k + d + 1 + 1)) (be (2 * k + d + 1 + 1) (k + 1)) F)) a b = 0 := by
    intro a b ha hb
    rw [e] at ha hb
    exact PF_pb (by omega) hF ha hb
  have z1 := HF_vzero (k := k + 1) (d := d)
    (F := PF (2 * k + d + 1) (k + 1) (pb (al (2 * k + d + 1 + 1)) (be (2 * k + d + 1 + 1) (k + 1)) F))
    (fun a b ha hb => (z a b ha hb).1)
  have z2 := HF_vzero (k := k + 1) (d := d)
    (F := sw (PF (2 * k + d + 1) (k + 1) (pb (al (2 * k + d + 1 + 1)) (be (2 * k + d + 1 + 1) (k + 1)) F)))
    (fun a b ha hb => (z b a hb ha).1)
  have z3 := HF_vzero (k := k + 1) (d := d)
    (F := PF (2 * k + d + 1) (k + 1) (sw (pb (al (2 * k + d + 1 + 1)) (be (2 * k + d + 1 + 1) (k + 1)) F)))
    (fun a b ha hb => (z a b ha hb).2)
  have z4 := HF_vzero (k := k + 1) (d := d)
    (F := sw (PF (2 * k + d + 1) (k + 1) (sw (pb (al (2 * k + d + 1 + 1)) (be (2 * k + d + 1 + 1) (k + 1)) F))))
    (fun a b ha hb => (z b a hb ha).2)
  rw [HF_succ_step, HF_succ_step, g1, g2, z1, z2, z3, z4]
  ring

/-- **The image of `Z(n-1,k+1)` under the vertex maps of the step `n` is the image of `Z(n-3,k)`** (`n = 2k + d + 4`). -/
theorem collar_image : ∀ (k d : ℕ) {F : Fn (Finset ℕ)}, Nd2 F →
    HF (k + 1) (d + 1) (pb (al (2 * k + d + 1)) (be (2 * k + d + 1) (k + 1)) F) +
      HF (k + 1) (d + 1) (sw (pb (al (2 * k + d + 1)) (be (2 * k + d + 1) (k + 1)) F)) =
    HF k (d + 1) (GF (2 * k + d + 1) k F) + HF k (d + 1) (sw (GF (2 * k + d + 1) k F))
  | k, 0, F, _ => collar_zero k F
  | k, d + 1, _, hF => collar_succ k d hF

/-- **The boundary of `H(n,k)` is `Z(n-1,k)`**, for `n = 2k + d + 1`. -/
theorem HF_bd : ∀ (k d : ℕ) (F : Fn (Finset ℕ)), Nd2 F → HF k (d + 1) (dd F) = HF k d F + HF k d (sw F)
  | 0, 0, F, _ => by
    show dd F [∅] [∅] = F [∅] [] + F [] [∅]
    simp only [dd, dl, add_zero]
    exact add_comm _ _
  | 0, 1, F, _ => (z2 (F [∅] [∅])).symm
  | 0, _ + 2, _, _ => (add_zero (0 : ZMod 2)).symm
  | k + 1, 0, F, hF => by
    have h : HF k 1 (dd (GF (2 * k) k F)) = HF k 0 (GF (2 * k) k F) + HF k 0 (sw (GF (2 * k) k F)) :=
      HF_bd k 0 (GF (2 * k) k F) (hF.GF _ _)
    have e1 : GF (2 * k) k F [Od k] [] = F [] [Ev (k + 1)] := by
      show F [] [gw (2 * k) k (Od k)] = _
      rw [gw_Od]
    have e2 : sw (GF (2 * k) k F) [Od k] [] = F [cl (Ev (k + 1)) (2 * k + 3)] [] := by
      show F [g (2 * k + 3) (Od k)] [] = _
      rw [g_Od]
    have e3 : ∀ x y : Finset ℕ, dd F [x] [y] = F [] [y] + F [x] [] := fun x y => by simp only [dd, dl, add_zero]
    rw [HF_zero, HF_zero, e1, e2, ← GF_dd] at h
    show HF (k + 1) 1 (dd F) = F [Od (k + 1)] [] + F [] [Od (k + 1)]
    rw [HF_succ_one, h, e3, e3]
    linear_combination (F [cl (Ev (k + 1)) (2 * k + 3)] [] + F [] [Ev (k + 1)]) * two_z
  | k + 1, d + 1, F, hF => by
    have hP : Nd2 (PF (2 * k + d + 1) (k + 1) F) := hF.pp _ _
    have i1 := HF_bd (k + 1) d (PF (2 * k + d + 1) (k + 1) F) hP
    have i2 : HF (k + 1) (d + 1) (dd (sw (PF (2 * k + d + 1) (k + 1) F))) =
        HF (k + 1) d (sw (PF (2 * k + d + 1) (k + 1) F)) + HF (k + 1) d (PF (2 * k + d + 1) (k + 1) F) :=
      HF_bd (k + 1) d (sw (PF (2 * k + d + 1) (k + 1) F)) hP.sw
    have i3 : HF k (d + 2) (dd (GF (2 * k + d + 1) k F)) =
        HF k (d + 1) (GF (2 * k + d + 1) k F) + HF k (d + 1) (sw (GF (2 * k + d + 1) k F)) :=
      HF_bd k (d + 1) (GF (2 * k + d + 1) k F) (hF.GF _ _)
    have i4 := collar_image k d hF
    have e : PF (2 * k + d + 1) (k + 1) (dd F) = fun a b => (dd (PF (2 * k + d + 1) (k + 1) F) a b + F a b) +
        pb (al (2 * k + d + 1)) (be (2 * k + d + 1) (k + 1)) F a b := funext fun a => funext fun b => pp_dd _ _ F a b
    have j1 : HF (k + 1) (d + 1) (PF (2 * k + d + 1) (k + 1) (dd F)) =
        HF (k + 1) (d + 1) (dd (PF (2 * k + d + 1) (k + 1) F)) + HF (k + 1) (d + 1) F +
          HF (k + 1) (d + 1) (pb (al (2 * k + d + 1)) (be (2 * k + d + 1) (k + 1)) F) := by
      rw [e, HF_add (k + 1) (d + 1) (fun a b => dd (PF (2 * k + d + 1) (k + 1) F) a b + F a b)
        (pb (al (2 * k + d + 1)) (be (2 * k + d + 1) (k + 1)) F), HF_add (k + 1) (d + 1) (dd (PF (2 * k + d + 1) (k + 1) F)) F]
    have j2 : HF (k + 1) (d + 1) (sw (PF (2 * k + d + 1) (k + 1) (dd F))) =
        HF (k + 1) (d + 1) (dd (sw (PF (2 * k + d + 1) (k + 1) F))) + HF (k + 1) (d + 1) (sw F) +
          HF (k + 1) (d + 1) (sw (pb (al (2 * k + d + 1)) (be (2 * k + d + 1) (k + 1)) F)) := by
      have h1 := HF_add (k + 1) (d + 1) (fun a b => sw (dd (PF (2 * k + d + 1) (k + 1) F)) a b + sw F a b)
        (sw (pb (al (2 * k + d + 1)) (be (2 * k + d + 1) (k + 1)) F))
      have h2 := HF_add (k + 1) (d + 1) (sw (dd (PF (2 * k + d + 1) (k + 1) F))) (sw F)
      have h3 : HF (k + 1) (d + 1) (sw (dd (PF (2 * k + d + 1) (k + 1) F))) =
          HF (k + 1) (d + 1) (dd (sw (PF (2 * k + d + 1) (k + 1) F))) := by rw [sw_dd]
      rw [e]
      exact h1.trans (by rw [h2, h3])
    show HF (k + 1) (d + 2) (dd F) = HF (k + 1) (d + 1) F + HF (k + 1) (d + 1) (sw F)
    rw [HF_succ_step, j1, j2, i1, i2, GF_dd, i3]
    linear_combination i4 + (HF (k + 1) d (PF (2 * k + d + 1) (k + 1) F) + HF (k + 1) d (sw (PF (2 * k + d + 1) (k + 1) F)) +
      HF k (d + 1) (GF (2 * k + d + 1) k F) + HF k (d + 1) (sw (GF (2 * k + d + 1) k F))) * two_z
  termination_by k d => (k, d)

end SGCrit.QGXG.Low
