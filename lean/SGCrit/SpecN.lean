import SGCrit.Shape.Word

/-!
# Statement: Theorem 4.4 of the note (version 8), a long run after the long component

Let `VW` be an interlacing edge of `SG(n,k)`, `d = n - 2k` and `D = [n] \ (V ∪ W)`. Positions are `0, …, n - 1`; the note's `[n]` is
`1, …, n`.

* `SpecialEdge V W X Y`: `X` and `Y` are disjoint vertices of `SG(n,k)` contained in `V ∪ W`, that is, `{X, Y}` is a special edge.
* `FirstFlip t V W X Y q`: `X` agrees with `V`, and `Y` with `W`, on the first `t` positions, and `q` is the first position in `V ∪ W`
  where it is the other way round. If the first `t` positions are the component `P_0`, then `q` is the smallest element of `Q_e`, the
  first flipped component of `e = {X, Y}`.
* `ChainForm t r V W`: the hypotheses of the theorem for `P_0 = {0, …, t - 1}` and the run `R = {t, …, t + r - 1}` of `D`: the component
  `C_1` starts at `t + r` (if `t + r < n`); `t ≥ d + 2`; for every special edge other than `{V, W}`, either `Q_e = C_1`, or the run of `D`
  just before `Q_e` has length one; and if `Q_e = C_1` for some special edge, then `t ≥ 2r`.
* `stmt_chain`: if the edge has this form after a rotation, or after a reflection and a rotation, then it is critical.
  `stmt_chain_colouring` is the colouring part.

The condition does not ask that `P_0` begins at `0`, only that the first `t` positions lie in `V ∪ W`. The cases `r = 0` and `d = 0` are
allowed; they give no further edges with `d ≥ 1`. For `d ≥ 1` and `r = 1` the theorem contains Theorem 4.2 (`stmt_long`). The statements
`stmt_chain` and `stmt_chain_colouring` have no named input; they are proved in `SGCrit.Shape.ChainThm`. -/

namespace SGCrit.Shape

variable {n k : ℕ}

/-- `X` and `Y` are disjoint and contained in `V ∪ W`: `{X, Y}` is a special edge. -/
def SpecialEdge (V W X Y : SGVert n k) : Prop := X.1 ⊆ V.1 ∪ W.1 ∧ Y.1 ⊆ V.1 ∪ W.1 ∧ Disjoint X.1 Y.1

/-- At the position `x`, `X` agrees with `V` and `Y` agrees with `W`. -/
def Agree (V W X Y : SGVert n k) (x : Fin n) : Prop := (x ∈ X.1 ↔ x ∈ V.1) ∧ (x ∈ Y.1 ↔ x ∈ W.1)

/-- `X` agrees with `V` and `Y` with `W` on the first `t` positions, and `q` is the first position in `V ∪ W` where `X` agrees with `W` and
`Y` with `V`. -/
def FirstFlip (t : ℕ) (V W X Y : SGVert n k) (q : Fin n) : Prop :=
  (∀ x : Fin n, x.val < t → Agree V W X Y x) ∧ q ∈ V.1 ∪ W.1 ∧ Agree V W Y X q ∧ ∀ x : Fin n, x.val < q.val → Agree V W X Y x

/-- The hypotheses of Theorem 4.4 in normal position; see the header of this file. -/
structure ChainForm (t r : ℕ) (V W : SGVert n k) : Prop where
  le : t + r ≤ n
  comp : ∀ x : Fin n, x.val < t → x ∈ V.1 ∪ W.1
  run : ∀ x : Fin n, t ≤ x.val → x.val < t + r → x ∉ V.1 ∪ W.1
  next : ∀ x : Fin n, x.val = t + r → x ∈ V.1 ∪ W.1
  long : n - 2 * k + 2 ≤ t
  single : ∀ (X Y : SGVert n k) (q : Fin n), SpecialEdge V W X Y → FirstFlip t V W X Y q →
    q.val = t + r ∨ ∃ a : Fin n, a.val + 2 = q.val ∧ a ∈ V.1 ∪ W.1
  room : (∃ (X Y : SGVert n k) (q : Fin n), SpecialEdge V W X Y ∧ FirstFlip t V W X Y q ∧ q.val = t + r) → 2 * r ≤ t

/-- Colouring part of `stmt_chain` (with no named input). -/
def stmt_chain_colouring : Prop :=
  ∀ (n k : ℕ) (V W : SGVert n k), (SG n k).Adj V W → Interlacing V.1 W.1 →
    (∃ t r m : ℕ, ChainForm t r (rotV m V) (rotV m W) ∨ ChainForm t r (rotV m (reflV V)) (rotV m (reflV W))) →
      ((SG n k).deleteEdges {s(V, W)}).Colorable (n - 2 * k + 1)

/-- Theorem 4.4 of the note (version 8), with no named input: an interlacing edge that has the form `ChainForm` after a rotation, or after a
reflection and a rotation, is critical. -/
def stmt_chain : Prop :=
  ∀ (n k : ℕ) (V W : SGVert n k), (SG n k).Adj V W → Interlacing V.1 W.1 →
    (∃ t r m : ℕ, ChainForm t r (rotV m V) (rotV m W) ∨ ChainForm t r (rotV m (reflV V)) (rotV m (reflV W))) →
      IsCriticalEdge (SG n k) s(V, W)

end SGCrit.Shape
