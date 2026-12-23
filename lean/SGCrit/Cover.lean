import SGCrit.Cert
import SGCrit.Arc

/-!
# Mask tests for interlacing, three consecutive elements and regularity

`altOK n a b` checks on masks that, going forward along `C_n` from any element of `a` (resp. `b`), the first
element of `a ∪ b` lies in `b` (resp. `a`). Every interlacing edge passes it (`altOK_of_interlacing`), so a
finite check over all pairs of masks that pass it covers all interlacing edges. `noThree` tests that no three
cyclically consecutive positions lie in a set, and `regOK` that a set is regular.
-/

namespace SGCrit

/-- The first `t ∈ [s, s + fuel)` with bit `(x + t) % n` of `u` set, returned as the position `(x + t) % n`. -/
def hitAux (n u x : ℕ) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | fuel + 1, t => if u.testBit ((x + t) % n) then some ((x + t) % n) else hitAux n u x fuel (t + 1)

/-- The first element of `u` strictly after `x` along `C_n` (at most `n - 1` steps). -/
def nextHit (n u x : ℕ) : Option ℕ := hitAux n u x (n - 1) 1

theorem hitAux_some {n u x : ℕ} : ∀ (fuel s z : ℕ), hitAux n u x fuel s = some z →
    ∃ t, s ≤ t ∧ t < s + fuel ∧ z = (x + t) % n ∧ u.testBit z = true ∧
      ∀ t', s ≤ t' → t' < t → u.testBit ((x + t') % n) = false
  | 0, s, z, h => by simp [hitAux] at h
  | fuel + 1, s, z, h => by
    unfold hitAux at h
    by_cases hb : u.testBit ((x + s) % n) = true
    · rw [ite_eq_left hb] at h
      cases h
      exact ⟨s, le_refl _, by omega, rfl, hb, fun t' h1 h2 => absurd h2 (by omega)⟩
    · rw [ite_eq_right hb] at h
      obtain ⟨t, h1, h2, h3, h4, h5⟩ := hitAux_some fuel (s + 1) z h
      refine ⟨t, by omega, by omega, h3, h4, fun t' h6 h7 => ?_⟩
      rcases Nat.eq_or_lt_of_le h6 with rfl | h8
      · simpa using hb
      · exact h5 t' h8 h7

theorem hitAux_ne_none {n u x : ℕ} : ∀ (fuel s t : ℕ), s ≤ t → t < s + fuel →
    u.testBit ((x + t) % n) = true → hitAux n u x fuel s ≠ none
  | 0, s, t, h1, h2, _ => absurd h2 (by omega)
  | fuel + 1, s, t, h1, h2, h3 => by
    unfold hitAux
    by_cases hb : u.testBit ((x + s) % n) = true
    · rw [ite_eq_left hb]; simp
    · rw [ite_eq_right hb]
      rcases Nat.eq_or_lt_of_le h1 with rfl | h4
      · exact absurd h3 hb
      · exact hitAux_ne_none fuel (s + 1) t (by omega) (by omega) h3

/-- `nextHit` lands in `v`. -/
def hitIn (n u x v : ℕ) : Bool :=
  match nextHit n u x with
  | some z => v.testBit z
  | none => false

/-- The alternation test. -/
def altOK (n a b : ℕ) : Bool :=
  (List.range n).all (fun x => (!(a.testBit x) || hitIn n (Nat.lor a b) x b) &&
    (!(b.testBit x) || hitIn n (Nat.lor a b) x a))

/-- No three cyclically consecutive positions in `u`. -/
def noThree (n u : ℕ) : Bool :=
  (List.range n).all (fun x => !(u.testBit x && u.testBit ((x + 1) % n) && u.testBit ((x + 2) % n)))

/-- `v` is regular: every three cyclically consecutive positions meet it. -/
def regOK (n v : ℕ) : Bool :=
  (List.range n).all (fun x => v.testBit x || v.testBit ((x + 1) % n) || v.testBit ((x + 2) % n))

/-! ### Arithmetic along `C_n` -/

theorem add_mod_cases {n x t : ℕ} (hx : x < n) (ht : t < n) :
    (x + t) % n = if x + t < n then x + t else x + t - n := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Stepping `t ∈ [1, n)` forward from `x` lands at distance `t`. -/
theorem fwd_step {n : ℕ} (x : Fin n) (t : ℕ) (ht1 : 1 ≤ t) (ht : t < n) :
    fwd x ⟨(x.val + t) % n, Nat.mod_lt _ (by omega)⟩ = t := by
  rw [fwd_eq]
  have hx := x.isLt
  simp only
  rw [add_mod_cases hx ht]
  split_ifs <;> omega

theorem step_fwd {n : ℕ} (x y : Fin n) (h : x ≠ y) :
    1 ≤ fwd x y ∧ fwd x y < n ∧ (x.val + fwd x y) % n = y.val := by
  have hne : x.val ≠ y.val := fun e => h (Fin.ext e)
  have hx := x.isLt
  have hy := y.isLt
  rw [fwd_eq]
  split_ifs with h1
  · refine ⟨by omega, by omega, ?_⟩
    rw [show x.val + (y.val - x.val) = y.val by omega, Nat.mod_eq_of_lt hy]
  · refine ⟨by omega, by omega, ?_⟩
    rw [show x.val + (y.val + n - x.val) = y.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hy]

theorem step_ne {n : ℕ} (x : ℕ) (hx : x < n) (t : ℕ) (ht1 : 1 ≤ t) (ht : t < n) : (x + t) % n ≠ x := by
  rw [add_mod_cases hx ht]
  split_ifs <;> omega

/-! ### Interlacing passes the alternation test -/

theorem testBit_lor_toMask {n : ℕ} (A B : Finset (Fin n)) (i : Fin n) :
    (Nat.lor (toMask A) (toMask B)).testBit i = true ↔ i ∈ A ∨ i ∈ B := by
  show (toMask A ||| toMask B).testBit i = true ↔ _
  rw [Nat.testBit_or, Bool.or_eq_true, testBit_toMask_fin, testBit_toMask_fin]

/-- One half of the alternation test: the first element of `A ∪ B` after an element of `A` lies in `B`. -/
theorem hitIn_of_interlacing {n : ℕ} {A B : Finset (Fin n)} (hdisj : Disjoint A B) (hB : B.Nonempty)
    (hil : ∀ x ∈ A, ∀ x' ∈ A, x ≠ x' → ∃ y ∈ B, 0 < fwd x y ∧ fwd x y < fwd x x') (x : Fin n) (hx : x ∈ A) :
    hitIn n (Nat.lor (toMask A) (toMask B)) x (toMask B) = true := by
  have hn := x.isLt
  obtain ⟨y, hy⟩ := hB
  have hxy : x ≠ y := fun e => Finset.disjoint_left.mp hdisj hx (e ▸ hy)
  obtain ⟨hy1, hy2, hy3⟩ := step_fwd x y hxy
  have hhit : nextHit n (Nat.lor (toMask A) (toMask B)) x ≠ none := by
    apply hitAux_ne_none (n - 1) 1 (fwd x y) hy1 (by omega)
    rw [hy3]
    exact (testBit_lor_toMask A B y).mpr (Or.inr hy)
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp hhit
  obtain ⟨t, ht1, ht2, rfl, hzb, hmin⟩ := hitAux_some (n - 1) 1 z hz
  unfold hitIn
  rw [hz]
  simp only
  have htn : t < n := by omega
  set zf : Fin n := ⟨(x.val + t) % n, Nat.mod_lt _ (by omega)⟩ with hzf
  have hzmem : zf ∈ A ∨ zf ∈ B := (testBit_lor_toMask A B zf).mp hzb
  rcases hzmem with hzA | hzB
  · exfalso
    have hxz : x ≠ zf := by
      intro e
      exact step_ne x.val hn t ht1 htn (congrArg Fin.val e).symm
    obtain ⟨y', hy'B, hy'1, hy'2⟩ := hil x hx zf hzA hxz
    rw [hzf, fwd_step x t ht1 htn] at hy'2
    have hxy' : x ≠ y' := fun e => Finset.disjoint_left.mp hdisj hx (e ▸ hy'B)
    obtain ⟨-, -, hy'3⟩ := step_fwd x y' hxy'
    have := hmin (fwd x y') (by omega) hy'2
    rw [hy'3] at this
    have h2 := (testBit_lor_toMask A B y').mpr (Or.inr hy'B)
    rw [this] at h2
    exact Bool.false_ne_true h2
  · exact (testBit_toMask_fin B zf).mpr hzB

theorem altOK_of_interlacing {n : ℕ} {A B : Finset (Fin n)} (hdisj : Disjoint A B) (hA : A.Nonempty)
    (hB : B.Nonempty) (hil : Interlacing A B) : altOK n (toMask A) (toMask B) = true := by
  unfold altOK
  rw [List.all_eq_true]
  intro x hx
  have hxn : x < n := List.mem_range.mp hx
  rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_true']
  constructor
  · by_cases h : (toMask A).testBit x = true
    · right
      have hxA : (⟨x, hxn⟩ : Fin n) ∈ A := (testBit_toMask_fin A ⟨x, hxn⟩).mp h
      exact hitIn_of_interlacing hdisj hB hil.1 ⟨x, hxn⟩ hxA
    · left; simpa using h
  · by_cases h : (toMask B).testBit x = true
    · right
      have hxB : (⟨x, hxn⟩ : Fin n) ∈ B := (testBit_toMask_fin B ⟨x, hxn⟩).mp h
      have := hitIn_of_interlacing hdisj.symm hA hil.2 ⟨x, hxn⟩ hxB
      rwa [show Nat.lor (toMask B) (toMask A) = Nat.lor (toMask A) (toMask B) from Nat.lor_comm _ _] at this
    · left; simpa using h

/-! ### Three consecutive elements and regularity -/

theorem cycSucc_val_mod {n : ℕ} (x : Fin n) : (cycSucc x).val = (x.val + 1) % n := rfl

theorem noThree_of {n : ℕ} {A B : Finset (Fin n)}
    (h : ¬ ∃ x : Fin n, (x ∈ A ∨ x ∈ B) ∧ (cycSucc x ∈ A ∨ cycSucc x ∈ B) ∧
      (cycSucc (cycSucc x) ∈ A ∨ cycSucc (cycSucc x) ∈ B)) :
    noThree n (Nat.lor (toMask A) (toMask B)) = true := by
  unfold noThree
  rw [List.all_eq_true]
  intro x hx
  have hxn : x < n := List.mem_range.mp hx
  rw [Bool.not_eq_true']
  by_contra hc
  rw [Bool.not_eq_false, Bool.and_eq_true, Bool.and_eq_true] at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  apply h
  refine ⟨⟨x, hxn⟩, (testBit_lor_toMask A B ⟨x, hxn⟩).mp h1, ?_, ?_⟩
  · exact (testBit_lor_toMask A B (cycSucc ⟨x, hxn⟩)).mp h2
  · have e : (cycSucc (cycSucc (⟨x, hxn⟩ : Fin n))).val = (x + 2) % n := by
      rw [cycSucc_val_mod, cycSucc_val_mod]
      show ((x + 1) % n + 1) % n = (x + 2) % n
      simp only [Nat.mod_add_mod, Nat.add_assoc]
    have : (Nat.lor (toMask A) (toMask B)).testBit (cycSucc (cycSucc (⟨x, hxn⟩ : Fin n))).val = true := by
      rw [e]; exact h3
    exact (testBit_lor_toMask A B _).mp this

theorem isRegular_of_regOK {n : ℕ} {A : Finset (Fin n)} (h : regOK n (toMask A) = true) : IsRegular A := by
  intro x
  unfold regOK at h
  rw [List.all_eq_true] at h
  have hx := h x.val (List.mem_range.mpr x.isLt)
  rw [Bool.or_eq_true, Bool.or_eq_true] at hx
  have e2 : (cycSucc (cycSucc x)).val = (x.val + 2) % n := by
    rw [cycSucc_val_mod, cycSucc_val_mod]
    show ((x.val + 1) % n + 1) % n = (x.val + 2) % n
    simp only [Nat.mod_add_mod, Nat.add_assoc]
  rcases hx with (h1 | h2) | h3
  · exact Or.inl ((testBit_toMask_fin A x).mp h1)
  · exact Or.inr (Or.inl ((testBit_toMask_fin A (cycSucc x)).mp h2))
  · refine Or.inr (Or.inr ((testBit_toMask_fin A (cycSucc (cycSucc x))).mp ?_))
    rw [e2]; exact h3

end SGCrit
