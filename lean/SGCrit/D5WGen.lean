import SGCrit.Rup

/-!
# The `d = 5` witness: the clause list

`cnf` says that `SG(9,2) - VW`, for `V = {0, 4}` and `W = {2, 6}` (the note's `{1,5}` and `{3,7}`), has a proper
colouring with `6` colours in which `V` and `W` get colour `0` and the vertices `{1,3}`, `{2,5}`, `{6,8}` get the
colours `1`, `2`, `3`. The vertices of `SG(9,2)` are numbered `0, …, 26` in the order of their masks in `vm` (bit `i`
for the element `i` of `Fin 9`; lexicographic order), and the variable `6v + c + 1` says that vertex `v` has colour
`c`. The clauses are: for each vertex, that it has one of the colours `0, …, 5`; for each edge `{u, w}` of
`SG(9,2) - VW` and each colour `c`, that `u` and `w` do not both have colour `c`; and the five colour constraints
above, as unit clauses.
-/

namespace SGCrit.D5W

/-- The vertices of `SG(9,2)` as masks, in lexicographic order. -/
def vm : List ℕ :=
  [5, 9, 17, 33, 65, 129, 10, 18, 34, 66, 130, 258, 20, 36, 68, 132, 260, 40, 72, 136, 264, 80, 144, 272, 160, 288,
    320]

/-- The variable "vertex `v` has colour `c`". -/
def lit (v c : ℕ) : ℤ := ((6 * v + c + 1 : ℕ) : ℤ)

/-- `u < w`, the masks of `u` and `w` are disjoint, and `{u, w}` is not the pair of masks of `V = {0, 4}` (`17`) and
`W = {2, 6}` (`68`). -/
def edgeOK (u w : ℕ) : Bool :=
  decide (u < w ∧ vm.getD u 0 &&& vm.getD w 0 = 0 ∧ ¬ (vm.getD u 0 = 17 ∧ vm.getD w 0 = 68) ∧
    ¬ (vm.getD u 0 = 68 ∧ vm.getD w 0 = 17))

/-- Every vertex has one of the colours `0, …, 5`. -/
def aloCl : List (List ℤ) := (List.range 27).map fun v => (List.range 6).map fun c => lit v c

/-- The two ends of an edge of `SG(9,2) - VW` have different colours. -/
def edgeCl : List (List ℤ) :=
  (List.range 27).flatMap fun u => (List.range 27).flatMap fun w =>
    if edgeOK u w then (List.range 6).map fun c => [-lit u c, -lit w c] else []

/-- `V` (vertex `2`) and `W` (vertex `14`) have colour `0`; the vertices `6`, `13`, `26` (`{1,3}`, `{2,5}`, `{6,8}`)
have colours `1`, `2`, `3`. -/
def unitCl : List (List ℤ) := [[lit 2 0], [lit 14 0], [lit 6 1], [lit 13 2], [lit 26 3]]

/-- The clause list. -/
def cnf : List (List ℤ) := aloCl ++ edgeCl ++ unitCl

end SGCrit.D5W
