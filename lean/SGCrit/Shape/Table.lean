import SGCrit.Shape.Star

/-!
# The incidence numbers of all vertices, by recursion

The number `incid x (cycSets n k)` (`SGCrit.Shape.Star`) says which vertices of `SG(n,k)` contain the position `x`. Its definition goes
through all vertices. The lists `pathSets` and `cycSets` are built by appending shorter lists of the same kind, so these numbers satisfy a
recursion in `n` and `k` that does not list the vertices: `cntP` and `cntC` count the sets, and `incP` and `incC` compute the incidence
numbers. `cntC_eq` and `tabC_eq` prove that the results are `(cycSets n k).length` and `table n (cycSets n k)`; the kernel evaluates
`cntC` and `tabC` quickly also for large `n`. -/

namespace SGCrit.Shape

/-! ### Incidence numbers of appended lists -/

theorem incid_append (x : ℕ) : ∀ A B : List ℕ, incid x (A ++ B) = incid x A + 2 ^ A.length * incid x B
  | [], B => by rw [List.nil_append, incid, List.length_nil, Nat.pow_zero, Nat.one_mul, Nat.zero_add]
  | m :: A, B => by
    rw [List.cons_append, incid, incid, incid_append x A B, List.length_cons, Nat.pow_succ]
    ring

/-- Adding another position to all entries does not change the incidence number of `x`. -/
theorem incid_map_ne {x y : ℕ} (h : y ≠ x) : ∀ l : List ℕ, incid x (l.map (fun m => m ||| 2 ^ y)) = incid x l
  | [] => rfl
  | m :: l => by
    have e : (m ||| 2 ^ y).testBit x = m.testBit x := by
      rw [Nat.testBit_or, Nat.testBit_two_pow, decide_eq_false h, Bool.or_false]
    rw [List.map_cons, incid, incid, incid_map_ne h l, e]

/-- If `x` is added to all entries, all binary digits of the incidence number are `1`. -/
theorem incid_map_self (x : ℕ) : ∀ l : List ℕ, incid x (l.map (fun m => m ||| 2 ^ x)) = 2 ^ l.length - 1
  | [] => rfl
  | m :: l => by
    have e : (m ||| 2 ^ x).testBit x = true := by
      rw [Nat.testBit_or, Nat.testBit_two_pow, decide_eq_true rfl, Bool.or_true]
    have h : 1 ≤ 2 ^ l.length := Nat.one_le_two_pow
    rw [List.map_cons, incid, incid_map_self x l, e, ite_eq_left rfl, List.length_cons, Nat.pow_succ]
    omega

theorem incid_zero (x : ℕ) : incid x [0] = 0 := by
  rw [incid, incid, Nat.zero_testBit, ite_eq_right Bool.false_ne_true]

theorem incid_two_pow (x y : ℕ) : incid x [2 ^ y] = if y = x then 1 else 0 := by
  rw [incid, incid, Nat.testBit_two_pow]
  by_cases h : y = x
  · rw [decide_eq_true h, ite_eq_left rfl, ite_eq_left h]
  · rw [decide_eq_false h, ite_eq_right Bool.false_ne_true, ite_eq_right h]

/-! ### Sets on a path -/

theorem pathSets_two_zero (lo len : ℕ) : pathSets lo (len + 2) 0 = pathSets (lo + 1) (len + 1) 0 := by
  simp only [pathSets, List.append_nil]

theorem pathSets_two_succ (lo len k : ℕ) : pathSets lo (len + 2) (k + 1) =
    pathSets (lo + 1) (len + 1) (k + 1) ++ (pathSets (lo + 2) len k).map (fun m => m ||| 2 ^ lo) := by
  simp only [pathSets]

/-- The numbers of sets in `pathSets lo len k` and `pathSets lo (len + 1) k`, as functions of `k`. -/
noncomputable def cntP (len : ℕ) : (ℕ → ℕ) × (ℕ → ℕ) :=
  Nat.rec (motive := fun _ => (ℕ → ℕ) × (ℕ → ℕ))
    (fun k => if k = 0 then 1 else 0, fun k => if k = 0 then 1 else if k = 1 then 1 else 0)
    (fun _ r => (r.2, fun k => r.2 k + Nat.rec (motive := fun _ => ℕ) 0 (fun k' _ => r.1 k') k)) len

theorem cntP_eq (len : ℕ) : ∀ lo k : ℕ,
    (cntP len).1 k = (pathSets lo len k).length ∧ (cntP len).2 k = (pathSets lo (len + 1) k).length := by
  induction len with
  | zero =>
    intro lo k
    constructor
    · change (if k = 0 then 1 else 0) = _
      rw [pathSets]
      split_ifs <;> rfl
    · change (if k = 0 then 1 else if k = 1 then 1 else 0) = _
      rw [pathSets]
      split_ifs <;> rfl
  | succ len ih =>
    intro lo k
    refine ⟨(ih lo k).2, ?_⟩
    change (cntP len).2 k + Nat.rec (motive := fun _ => ℕ) 0 (fun k' _ => (cntP len).1 k') k = (pathSets lo (len + 2) k).length
    rw [(ih (lo + 1) k).2]
    cases k with
    | zero =>
      change _ + 0 = _
      rw [Nat.add_zero, pathSets_two_zero]
    | succ k' =>
      change _ + (cntP len).1 k' = _
      rw [pathSets_two_succ, List.length_append, List.length_map, (ih (lo + 2) k').1]

/-- The incidence numbers of the position `x` in `pathSets lo len k` and in `pathSets lo (len + 1) k`, as functions of `k`, where `y` is the
number of positions behind `x`: `x + y + 1 = lo + len`, respectively `x + y + 1 = lo + (len + 1)`. -/
noncomputable def incP (y len : ℕ) : (ℕ → ℕ) × (ℕ → ℕ) :=
  Nat.rec (motive := fun _ => (ℕ → ℕ) × (ℕ → ℕ))
    (fun _ => 0, fun k => if k = 1 then (if y = 0 then 1 else 0) else 0)
    (fun l r => (r.2, fun k => r.2 k + 2 ^ (cntP l).2 k *
      Nat.rec (motive := fun _ => ℕ) 0 (fun k' _ => if y = l + 1 then 2 ^ (cntP l).1 k' - 1 else r.1 k') k)) len

theorem incP_eq (len : ℕ) : ∀ lo k x y : ℕ,
    (x + y + 1 = lo + len → (incP y len).1 k = incid x (pathSets lo len k)) ∧
      (x + y + 1 = lo + (len + 1) → (incP y len).2 k = incid x (pathSets lo (len + 1) k)) := by
  induction len with
  | zero =>
    intro lo k x y
    constructor
    · intro _
      change 0 = _
      rw [pathSets]
      split_ifs
      · exact (incid_zero x).symm
      · rfl
    · intro h
      change (if k = 1 then (if y = 0 then 1 else 0) else 0) = _
      rw [pathSets]
      by_cases h0 : k = 0
      · rw [ite_eq_left h0, incid_zero, ite_eq_right (by omega)]
      · by_cases h1 : k = 1
        · rw [ite_eq_right h0, ite_eq_left h1, ite_eq_left h1, incid_two_pow]
          by_cases hy : y = 0
          · rw [ite_eq_left hy, ite_eq_left (by omega)]
          · rw [ite_eq_right hy, ite_eq_right (by omega)]
        · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h1]
          rfl
  | succ len ih =>
    intro lo k x y
    refine ⟨(ih lo k x y).2, fun h => ?_⟩
    change (incP y len).2 k + 2 ^ (cntP len).2 k *
      Nat.rec (motive := fun _ => ℕ) 0 (fun k' _ => if y = len + 1 then 2 ^ (cntP len).1 k' - 1 else (incP y len).1 k') k =
        incid x (pathSets lo (len + 2) k)
    rw [(ih (lo + 1) k x y).2 (by omega), (cntP_eq len (lo + 1) k).2]
    cases k with
    | zero =>
      change _ + _ * 0 = _
      rw [Nat.mul_zero, Nat.add_zero, pathSets_two_zero]
    | succ k' =>
      change _ + _ * (if y = len + 1 then 2 ^ (cntP len).1 k' - 1 else (incP y len).1 k') = _
      rw [pathSets_two_succ, incid_append]
      by_cases hy : y = len + 1
      · obtain rfl : x = lo := by omega
        rw [ite_eq_left hy, incid_map_self, (cntP_eq len (x + 2) k').1]
      · rw [ite_eq_right hy, incid_map_ne (show lo ≠ x by omega), (ih (lo + 2) k' x y).1 (by omega)]

/-- Positions behind the path are in none of the sets. -/
theorem incid_pathSets_of_le : ∀ (lo len k x : ℕ), lo + len ≤ x → incid x (pathSets lo len k) = 0
  | lo, 0, k, x, _ => by
    rw [pathSets]
    split_ifs
    · exact incid_zero x
    · rfl
  | lo, 1, k, x, h => by
    rw [pathSets]
    split_ifs
    · exact incid_zero x
    · rw [incid_two_pow, ite_eq_right (by omega)]
    · rfl
  | lo, len + 2, 0, x, h => by
    rw [pathSets_two_zero]
    exact incid_pathSets_of_le (lo + 1) (len + 1) 0 x (by omega)
  | lo, len + 2, k + 1, x, h => by
    rw [pathSets_two_succ, incid_append, incid_pathSets_of_le (lo + 1) (len + 1) (k + 1) x (by omega),
      incid_map_ne (show lo ≠ x by omega), incid_pathSets_of_le (lo + 2) len k x (by omega), Nat.mul_zero, Nat.add_zero]

/-! ### Vertices of `SG(n,k)` -/

/-- The number of vertices in `cycSets n k`. -/
noncomputable def cntC (n k : ℕ) : ℕ :=
  (cntP (n - 1)).1 k + Nat.rec (motive := fun _ => ℕ) 0 (fun k' _ => (cntP (n - 3)).1 k') k

theorem cntC_eq (n k : ℕ) : cntC n k = (cycSets n k).length := by
  cases k with
  | zero =>
    change (cntP (n - 1)).1 0 + 0 = (pathSets 1 (n - 1) 0 ++ []).length
    rw [Nat.add_zero, List.append_nil, (cntP_eq (n - 1) 1 0).1]
  | succ k' =>
    change (cntP (n - 1)).1 (k' + 1) + (cntP (n - 3)).1 k' =
      (pathSets 1 (n - 1) (k' + 1) ++ (pathSets 2 (n - 3) k').map (fun m => m ||| 1)).length
    rw [List.length_append, List.length_map, (cntP_eq (n - 1) 1 (k' + 1)).1, (cntP_eq (n - 3) 2 k').1]

/-- The incidence number of the position `x` in `cycSets n k`. -/
noncomputable def incC (n k x : ℕ) : ℕ :=
  (incP (n - 1 - x) (n - 1)).1 k + 2 ^ (cntP (n - 1)).1 k *
    Nat.rec (motive := fun _ => ℕ) 0
      (fun k' _ => if x = 0 then 2 ^ (cntP (n - 3)).1 k' - 1 else if x = n - 1 then 0 else (incP (n - 2 - x) (n - 3)).1 k') k

theorem incC_eq {n x : ℕ} (hn : 3 ≤ n) (hx : x < n) (k : ℕ) : incC n k x = incid x (cycSets n k) := by
  cases k with
  | zero =>
    change (incP (n - 1 - x) (n - 1)).1 0 + _ * 0 = incid x (pathSets 1 (n - 1) 0 ++ [])
    rw [Nat.mul_zero, Nat.add_zero, List.append_nil]
    exact (incP_eq (n - 1) 1 0 x (n - 1 - x)).1 (by omega)
  | succ k' =>
    change (incP (n - 1 - x) (n - 1)).1 (k' + 1) + 2 ^ (cntP (n - 1)).1 (k' + 1) *
        (if x = 0 then 2 ^ (cntP (n - 3)).1 k' - 1 else if x = n - 1 then 0 else (incP (n - 2 - x) (n - 3)).1 k') =
      incid x (pathSets 1 (n - 1) (k' + 1) ++ (pathSets 2 (n - 3) k').map (fun m => m ||| 2 ^ 0))
    rw [incid_append, (incP_eq (n - 1) 1 (k' + 1) x (n - 1 - x)).1 (by omega), (cntP_eq (n - 1) 1 (k' + 1)).1]
    by_cases h0 : x = 0
    · subst h0
      rw [ite_eq_left rfl, incid_map_self, (cntP_eq (n - 3) 2 k').1]
    · rw [ite_eq_right h0, incid_map_ne (fun h => h0 h.symm)]
      by_cases h1 : x = n - 1
      · rw [ite_eq_left h1, incid_pathSets_of_le 2 (n - 3) k' x (by omega)]
      · rw [ite_eq_right h1, (incP_eq (n - 3) 2 k' x (n - 2 - x)).1 (by omega)]

/-- The incidence numbers of all positions. -/
noncomputable def tabC (n k : ℕ) : List ℕ := (List.range n).map (incC n k)

theorem tabC_eq {n : ℕ} (hn : 3 ≤ n) (k : ℕ) : tabC n k = table n (cycSets n k) :=
  List.map_congr_left fun _ hx => incC_eq hn (List.mem_range.mp hx) k

end SGCrit.Shape
