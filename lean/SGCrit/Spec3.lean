import SGCrit.Spec2

/-!
# Six-chromatic Schrijver graphs: statements

This file states Theorem 1.3 of the note "Edges at regular vertices of Schrijver graphs are critical" (version 3),
and the forms of Lemmas 6.1 and 6.2 that its proof uses. The conventions are those of `SGCrit.Spec` and
`SGCrit.Spec2`. The proofs are in `SGCrit.Lemma61` (`lemma61`), `SGCrit.Lemma62` (`lemma62`) and `SGCrit.SixE`
(`colouring6`, `thm13`); the case analysis is in `SGCrit.Six`, `SGCrit.SixTools` and `SGCrit.SixA` ... `SGCrit.SixE`.

* `stmt_colouring6` (with no named input): for every `k ≥ 3`, if `VW` is an interlacing edge of `SG(2k+4,k)`, then
  `SG(2k+4,k) - VW` has a proper colouring with `5` colours.
* `stmt_thm13`: Theorem 1.3 relative to the named inputs `premise_LS (2k+4) k` and `premise_ST20 (2k+4) k`: for
  every `k ≥ 3`, an edge of `SG(2k+4,k)` is critical if and only if it is interlacing.
* `stmt_lemma61` (with no named input): Lemma 6.1, colouring part, in the case of at most two colours, which is the
  case used in the proof of Theorem 1.3.
* `stmt_lemma62` (with no named input): Lemma 6.2, colouring part, after a rotation that puts the run `{a, a+1}` of
  the lemma at the first two positions (`{0, 1}` here, `{1, 2}` in the note's numbering).
For both lemmas, criticality follows from the colouring under the named input `premise_LS n k`
(`critical_of_colorable`).
Since version 8 these named inputs are not needed: see `SGCrit.SpecI`.
-/

namespace SGCrit

/-- Theorem 1.3, colouring part (with no named input): for every `k ≥ 3`, if `VW` is an interlacing edge of
`SG(2k+4,k)`, then `SG(2k+4,k) - VW` has a proper colouring with `5` colours. -/
def stmt_colouring6 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ V W : SGVert (2 * k + 4) k, (SG (2 * k + 4) k).Adj V W → Interlacing V.1 W.1 →
    ((SG (2 * k + 4) k).deleteEdges {s(V, W)}).Colorable 5

/-- Theorem 1.3 relative to the named inputs for `(2k+4, k)`: for every `k ≥ 3`, an edge of the Schrijver graph
`SG(2k+4,k)` is critical if and only if it is interlacing. -/
def stmt_thm13 : Prop :=
  ∀ k : ℕ, 3 ≤ k → premise_LS (2 * k + 4) k → premise_ST20 (2 * k + 4) k →
    ∀ V W : SGVert (2 * k + 4) k, (SG (2 * k + 4) k).Adj V W →
      (IsCriticalEdge (SG (2 * k + 4) k) s(V, W) ↔ Interlacing V.1 W.1)

/-- Lemma 6.1 in the case of at most two colours (with no named input). Let `VW` be an edge of `SG(n,k)`, and let
`e_i = {Z_i, Y_i}` (`i ∈ ι`) be distinct special edges such that every special edge is `{V, W}` or some `e_i`.
Let `c_i = col i` be elements outside `V ∪ W`, each equal to `c` or to `c'`, with `c_i - 1 ∈ Y_i` and
`c_i + 1 ∈ Y_i`. Suppose that whenever `c_i ≠ c_j`, the set `Y_i ∩ Y_j` has fewer than `k - 2` elements outside
`N({c_i, c_j}) = {c_i - 1, c_i + 1, c_j - 1, c_j + 1}`. Then `SG(n,k) - VW` has a proper colouring with `n - 2k + 1`
colours.

With at most two colours, the sets `T` of the note's Lemma 6.1 with at least two elements are the sets
`{c_i, c_j}` with `c_i ≠ c_j`. Formally, "distinct" says that `Z_i = Z_j` or `Z_i = Y_j` forces `i = j`; the
special edges `e_i` may include `{V, W}`, and `x = c - 1` is written as `cycSucc x = c`. -/
def stmt_lemma61 : Prop :=
  ∀ (n k : ℕ) (V W : SGVert n k) (ι : Type) (Z Y : ι → Finset (Fin n)) (col : ι → Fin n) (c c' : Fin n),
    (SG n k).Adj V W →
    (∀ i, IsSpecialPair k V.1 W.1 (Z i) (Y i)) →
    (∀ i j, (Z i = Z j ∨ Z i = Y j) → i = j) →
    (∀ X' Y' : Finset (Fin n), IsSpecialPair k V.1 W.1 X' Y' →
      (X' = V.1 ∧ Y' = W.1) ∨ (X' = W.1 ∧ Y' = V.1) ∨ ∃ i, (X' = Z i ∧ Y' = Y i) ∨ (X' = Y i ∧ Y' = Z i)) →
    (∀ i, col i = c ∨ col i = c') →
    (∀ i, col i ∉ V.1 ∧ col i ∉ W.1) →
    (∀ i, (∀ x : Fin n, cycSucc x = col i → x ∈ Y i) ∧ cycSucc (col i) ∈ Y i) →
    (∀ i j, col i ≠ col j → ((Y i ∩ Y j).filter (fun x => cycSucc x ≠ col i ∧ x ≠ cycSucc (col i) ∧
      cycSucc x ≠ col j ∧ x ≠ cycSucc (col j))).card < k - 2) →
    ((SG n k).deleteEdges {s(V, W)}).Colorable (n - 2 * k + 1)

/-- Lemma 6.2 (with no named input), after a rotation that puts the run `{a, a+1}` of the lemma at the first two
positions `{0, 1}` (the note's `{1, 2}`): let `VW` be an interlacing edge of `SG(2k+4,k)` such that
`D = Fin (2k+4) \ (V ∪ W)` consists of the two runs `{0, 1}` and `{b, b+1}`, both components of `C_n[V ∪ W]` (the
positions `2, ..., b-1` and `b+2, ..., n-1`) have even size, and the component ending at `n - 1` (the note's
`a - 1`) has at least four elements. Then `SG(2k+4,k) - VW` has a proper colouring with `5` colours. -/
def stmt_lemma62 : Prop :=
  ∀ (k : ℕ) (V W : SGVert (2 * k + 4) k) (b : ℕ), (SG (2 * k + 4) k).Adj V W → Interlacing V.1 W.1 →
    (∀ x : Fin (2 * k + 4), x ∉ V.1 ∪ W.1 ↔ (x.val = 0 ∨ x.val = 1 ∨ x.val = b ∨ x.val = b + 1)) →
    3 ≤ b → (b - 2) % 2 = 0 → (2 * k + 4 - b - 2) % 2 = 0 → 4 ≤ 2 * k + 4 - b - 2 →
    ((SG (2 * k + 4) k).deleteEdges {s(V, W)}).Colorable 5

end SGCrit
