import SGCrit.Spec4

/-!
# Statements added in version 4 of this Lean record, second part (which accompanied version 3 of the note)

* `Lemma61Hyp`, `stmt_lemma61_gen`, `stmt_lemma61_gen_critical`: Lemma 6.1 as stated in the note, for any number of
  colours (record version 3 has the case of at most two colours, `stmt_lemma61`).
* `stmt_lemma62_general`, `stmt_lemma62_general_critical`: Lemma 6.2 in general position (record version 3 has it
  after the rotation that puts the run `{a, a+1}` at `{0, 1}`, `stmt_lemma62`).
* `stmt_example124`, `stmt_example124_critical`: the example in `SG(12,4)` of Section 9 of the note, version 4
  ("Interlacing edges"; Section 7 of version 3).

Since version 8 the named inputs of these statements are not needed: see `SGCrit.SpecI`.
-/

namespace SGCrit

/-- The hypotheses of Lemma 6.1, as stated in the note, for an edge `VW` of `SG(n,k)` and special edges
`e_i = {Z_i, Y_i}` (`i ∈ ι`) with colours `c_i = col i`:
* `VW` is an edge, every `e_i` is a special edge, the `e_i` are distinct (`Z_i = Z_j` or `Z_i = Y_j` forces
  `i = j`), and every special edge is `{V, W}` or some `e_i`; the `e_i` may include `{V, W}`;
* every `c_i` lies outside `V ∪ W` (in `D`), and `c_i - 1, c_i + 1 ∈ Y_i`;
* for every set `T` of at least two distinct colours and every choice of indices `sel c` with `c_{sel c} = c`
  (`c ∈ T`), the set `(⋂_{c ∈ T} Y_{sel c}) ∖ N(T)` has fewer than `k - |T|` elements, where
  `N(T) = {c - 1, c + 1 : c ∈ T}`. Here `x = c - 1` is written `cycSucc x = c`. -/
def Lemma61Hyp (n k : ℕ) (V W : SGVert n k) (ι : Type) (Z Y : ι → Finset (Fin n)) (col : ι → Fin n) : Prop :=
  (SG n k).Adj V W ∧
  (∀ i, IsSpecialPair k V.1 W.1 (Z i) (Y i)) ∧
  (∀ i j, (Z i = Z j ∨ Z i = Y j) → i = j) ∧
  (∀ X' Y' : Finset (Fin n), IsSpecialPair k V.1 W.1 X' Y' →
    (X' = V.1 ∧ Y' = W.1) ∨ (X' = W.1 ∧ Y' = V.1) ∨ ∃ i, (X' = Z i ∧ Y' = Y i) ∨ (X' = Y i ∧ Y' = Z i)) ∧
  (∀ i, col i ∉ V.1 ∧ col i ∉ W.1) ∧
  (∀ i, (∀ x : Fin n, cycSucc x = col i → x ∈ Y i) ∧ cycSucc (col i) ∈ Y i) ∧
  (∀ (T : Finset (Fin n)) (sel : Fin n → ι), 2 ≤ T.card → (∀ c ∈ T, col (sel c) = c) →
    (Finset.univ.filter (fun x : Fin n => (∀ c ∈ T, x ∈ Y (sel c)) ∧
      ∀ c ∈ T, cycSucc x ≠ c ∧ x ≠ cycSucc c)).card < k - T.card)

/-- Lemma 6.1 as stated in the note, colouring part (with no named input): under `Lemma61Hyp`, `SG(n,k) - VW` has a
proper colouring with `n - 2k + 1` colours. -/
def stmt_lemma61_gen : Prop :=
  ∀ (n k : ℕ) (V W : SGVert n k) (ι : Type) (Z Y : ι → Finset (Fin n)) (col : ι → Fin n),
    Lemma61Hyp n k V W ι Z Y col → ((SG n k).deleteEdges {s(V, W)}).Colorable (n - 2 * k + 1)

/-- Lemma 6.1 as stated in the note, relative to the named input `premise_LS n k`: under `Lemma61Hyp`, the edge `VW`
is critical. -/
def stmt_lemma61_gen_critical : Prop :=
  ∀ (n k : ℕ) (V W : SGVert n k) (ι : Type) (Z Y : ι → Finset (Fin n)) (col : ι → Fin n),
    premise_LS n k → Lemma61Hyp n k V W ι Z Y col → IsCriticalEdge (SG n k) s(V, W)

/-- Lemma 6.2 in general position, colouring part (with no named input). Let `VW` be an interlacing edge of
`SG(2k+4,k)` such that `D` (the complement of `V ∪ W`) consists of the two runs `{a, a+1}` and `{b, b+1}`. The
component from `a + 2` to `b - 1` has `fwd (a+1) b - 1` elements and the component `P` from `b + 2` to `a - 1` has
`fwd (b+1) a - 1` elements. If both have even size and `P` has at least four elements, then `SG(2k+4,k) - VW` has a
proper colouring with `5` colours. The hypothesis `2 ≤ fwd (a+1) b` is part of "two runs": with the bound on `P`,
it says that `{a, a+1}` and `{b, b+1}` are two separate runs (it excludes `b = a + 2`, a single run of four). -/
def stmt_lemma62_general : Prop :=
  ∀ (k : ℕ) (V W : SGVert (2 * k + 4) k) (a b : Fin (2 * k + 4)), (SG (2 * k + 4) k).Adj V W →
    Interlacing V.1 W.1 →
    (∀ x : Fin (2 * k + 4), x ∉ V.1 ∪ W.1 ↔ (x = a ∨ x = cycSucc a ∨ x = b ∨ x = cycSucc b)) →
    2 ≤ fwd (cycSucc a) b → (fwd (cycSucc a) b - 1) % 2 = 0 → (fwd (cycSucc b) a - 1) % 2 = 0 →
    4 ≤ fwd (cycSucc b) a - 1 →
    ((SG (2 * k + 4) k).deleteEdges {s(V, W)}).Colorable 5

/-- Lemma 6.2 in general position, relative to the named input `premise_LS (2k+4) k`: under the hypotheses of
`stmt_lemma62_general`, the edge `VW` is critical. -/
def stmt_lemma62_general_critical : Prop :=
  ∀ (k : ℕ) (V W : SGVert (2 * k + 4) k) (a b : Fin (2 * k + 4)), premise_LS (2 * k + 4) k →
    (SG (2 * k + 4) k).Adj V W → Interlacing V.1 W.1 →
    (∀ x : Fin (2 * k + 4), x ∉ V.1 ∪ W.1 ↔ (x = a ∨ x = cycSucc a ∨ x = b ∨ x = cycSucc b)) →
    2 ≤ fwd (cycSucc a) b → (fwd (cycSucc a) b - 1) % 2 = 0 → (fwd (cycSucc b) a - 1) % 2 = 0 →
    4 ≤ fwd (cycSucc b) a - 1 →
    IsCriticalEdge (SG (2 * k + 4) k) s(V, W)

/-- The vertex `V = {1,3,7,9}` of `SG(12,4)` of the example (the note's numbering; in Lean `{0,2,6,8}`). -/
def ex124V : SGVert 12 4 := ⟨{0, 2, 6, 8}, by decide, by unfold CycIndep; decide⟩

/-- The vertex `W = {2,4,8,10}` of `SG(12,4)` of the example (in Lean `{1,3,7,9}`). -/
def ex124W : SGVert 12 4 := ⟨{1, 3, 7, 9}, by decide, by unfold CycIndep; decide⟩

/-- The end `X = {1,3,8,10}` of the special edge of the example (in Lean `{0,2,7,9}`). -/
def ex124X : Finset (Fin 12) := {0, 2, 7, 9}

/-- The end `Y = {2,4,7,9}` of the special edge of the example (in Lean `{1,3,6,8}`). -/
def ex124Y : Finset (Fin 12) := {1, 3, 6, 8}

/-- The set `D = {5,6,11,12}` of the example (in Lean `{4,5,10,11}`). -/
def ex124D : Finset (Fin 12) := {4, 5, 10, 11}

/-- The example in `SG(12,4)` of Section 9 of the note, version 4 ("Interlacing edges"; Section 7 of version 3),
with no named input: `VW` is an interlacing edge,
neither end is regular, and `D = {5,6,11,12}`; the only special edge other than `{V, W}` is `{X, Y}`; for each end
`Z ∈ {X, Y}` and each `c ∈ D` some vertex `U` disjoint from `Z` has `U ∩ D = {c}` (from which the note concludes,
without a Lean proof here, that neither `X` nor `Y` can be recoloured in a colouring that gives every vertex meeting
`D` a colour from `U ∩ D`); nevertheless `SG(12,4) - VW` has a proper colouring with `5` colours, by Lemma 6.2 in
general position with `a = 5`. -/
def stmt_example124 : Prop :=
  (SG 12 4).Adj ex124V ex124W ∧ Interlacing ex124V.1 ex124W.1 ∧ ¬ IsRegular ex124V.1 ∧ ¬ IsRegular ex124W.1 ∧
  (∀ x : Fin 12, x ∉ ex124V.1 ∪ ex124W.1 ↔ x ∈ ex124D) ∧
  IsSpecialPair 4 ex124V.1 ex124W.1 ex124X ex124Y ∧
  (∀ X' Y' : Finset (Fin 12), IsSpecialPair 4 ex124V.1 ex124W.1 X' Y' →
    (X' = ex124V.1 ∧ Y' = ex124W.1) ∨ (X' = ex124W.1 ∧ Y' = ex124V.1) ∨ (X' = ex124X ∧ Y' = ex124Y) ∨
      (X' = ex124Y ∧ Y' = ex124X)) ∧
  (∀ Z, (Z = ex124X ∨ Z = ex124Y) → ∀ c ∈ ex124D, ∃ U : SGVert 12 4, Disjoint U.1 Z ∧ U.1 ∩ ex124D = {c}) ∧
  ((SG 12 4).deleteEdges {s(ex124V, ex124W)}).Colorable 5

/-- The example in `SG(12,4)`: under the Borsuk graph bound, the edge `VW` is critical (by Lemma 6.2, as in the
note). -/
def stmt_example124_critical : Prop :=
  BorsukGraphBound → IsCriticalEdge (SG 12 4) s(ex124V, ex124W)

end SGCrit
