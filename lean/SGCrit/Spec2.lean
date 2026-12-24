import SGCrit.Spec

/-!
# Five-chromatic Schrijver graphs: statements

This file states Theorem 1.2 and Lemma 5.1 of the note "Edges at regular vertices of Schrijver graphs are
critical". The conventions are those of `SGCrit.Spec`. The proofs are in `SGCrit.Lemma51` and `SGCrit.Five`.

* `Interlacing X Y` (Simonyi and Tardos [ST20]): between any two elements of `X` there is an element of `Y`, and
  vice versa. "Between" refers to the cyclic order of `C_n`: for distinct `x, x' ∈ X`, some element of `Y` lies
  strictly between `x` and `x'` on the way from `x` forward to `x'` (and, exchanging `x` and `x'`, also on the way
  back). `fwd x y = (y - x) mod n` is the number of steps from `x` forward to `y`. For the two ends of an edge
  (`|X| = |Y| = k`) this says that the elements of `X` and `Y` alternate along `C_n`, which is how the note states
  it: each of the `k` open arcs between cyclically consecutive elements of `X` contains an element of `Y`, hence
  exactly one (this equivalence is not used, and not proved, in Lean).
* `premise_ST20 n k`: [ST20, Theorem 20] for `SG(n,k)`: an edge that is not interlacing is not critical (named
  input of versions 2 and 3, proved with no named input in version 8 as `SGCrit.Fan.ST20_all`; it is used only for the
  "only if" direction of Theorem 1.2).
* `stmt_colouring5` (with no named input): if `VW` is an interlacing edge of `SG(2k+3,k)`, then `SG(2k+3,k) - VW`
  has a proper colouring with `4` colours.
* `stmt_thm12`: Theorem 1.2 relative to the named inputs `premise_LS (2k+3) k` and `premise_ST20 (2k+3) k`: for
  every `k ≥ 1`, an edge of `SG(2k+3,k)` is critical if and only if it is interlacing.
* `stmt_lemma51` (with no named input) and `stmt_lemma51_critical` (relative to `premise_LS n k`): Lemma 5.1 for
  every `n` and `k`. A special edge for the edge `VW` is a pair of disjoint vertices `X, Y` of `SG(n,k)` contained
  in `V ∪ W` (`IsSpecialPair`).

[ST20] is G. Simonyi and G. Tardos, *On 4-chromatic Schrijver graphs: their structure, non-3-colorability, and
critical edges*, Acta Math. Hungar. 161 (2020); as in the note, its results are numbered as in arXiv:1912.03724v1.
-/

namespace SGCrit

/-- The number of steps from `x` forward to `y` along `C_n`: `(y - x) mod n`. -/
def fwd {n : ℕ} (x y : Fin n) : ℕ := (y.val + n - x.val) % n

/-- `X` and `Y` interlace [ST20]: for any two distinct elements `x, x'` of `X`, some element of `Y` lies strictly
between them on the way from `x` forward to `x'` along `C_n`, and vice versa. For the two ends of an edge this says
that the elements of `X` and `Y` alternate along `C_n`, as in the note. -/
def Interlacing {n : ℕ} (X Y : Finset (Fin n)) : Prop :=
  (∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → ∃ y ∈ Y, 0 < fwd x y ∧ fwd x y < fwd x x') ∧
  (∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → ∃ x ∈ X, 0 < fwd y x ∧ fwd y x < fwd y y')

/-- The named input for `(n, k)`: [ST20, Theorem 20] for `SG(n,k)`: an edge of `SG(n,k)` that is not interlacing
is not critical. It is proved, with no named input, as `SGCrit.Fan.ST20_all`. -/
def premise_ST20 (n k : ℕ) : Prop :=
  ∀ V W : SGVert n k, (SG n k).Adj V W → ¬ Interlacing V.1 W.1 → ¬ IsCriticalEdge (SG n k) s(V, W)

/-- Theorem 1.2, colouring part (with no named input): if `VW` is an interlacing edge of `SG(2k+3,k)`, then
`SG(2k+3,k) - VW` has a proper colouring with `4` colours. -/
def stmt_colouring5 : Prop :=
  ∀ (k : ℕ) (V W : SGVert (2 * k + 3) k), (SG (2 * k + 3) k).Adj V W → Interlacing V.1 W.1 →
    ((SG (2 * k + 3) k).deleteEdges {s(V, W)}).Colorable 4

/-- Theorem 1.2 relative to the named inputs for `(2k+3, k)`: for every `k ≥ 1`, an edge of the Schrijver graph
`SG(2k+3,k)` is critical if and only if it is interlacing. -/
def stmt_thm12 : Prop :=
  ∀ k : ℕ, 1 ≤ k → premise_LS (2 * k + 3) k → premise_ST20 (2 * k + 3) k →
    ∀ V W : SGVert (2 * k + 3) k, (SG (2 * k + 3) k).Adj V W →
      (IsCriticalEdge (SG (2 * k + 3) k) s(V, W) ↔ Interlacing V.1 W.1)

/-- `X` and `Y` form a special edge for the edge `VW` of `SG(n,k)`: they are disjoint vertices of `SG(n,k)`
(independent `k`-subsets of `C_n`) contained in `V ∪ W`. -/
def IsSpecialPair {n : ℕ} (k : ℕ) (V W X Y : Finset (Fin n)) : Prop :=
  X ⊆ V ∪ W ∧ Y ⊆ V ∪ W ∧ Disjoint X Y ∧ X.card = k ∧ Y.card = k ∧ CycIndep X ∧ CycIndep Y

/-- Lemma 5.1, colouring part (with no named input): let `VW` be an edge of `SG(n,k)`. Suppose that `{X, Y}` is
the only special edge other than `{V, W}`, and that some `c` outside `V ∪ W` has `c - 1 ∈ Y` and `c + 1 ∈ Y`.
Then `SG(n,k) - VW` has a proper colouring with `n - 2k + 1` colours.

Formally, every special edge is `{V, W}` or `{X, Y}`; this also allows `{X, Y} = {V, W}`. `c - 1 ∈ Y` is written as:
every `x` with `cycSucc x = c` lies in `Y`. -/
def stmt_lemma51 : Prop :=
  ∀ (n k : ℕ) (V W : SGVert n k) (X Y : Finset (Fin n)) (c : Fin n), (SG n k).Adj V W →
    IsSpecialPair k V.1 W.1 X Y →
    (∀ X' Y' : Finset (Fin n), IsSpecialPair k V.1 W.1 X' Y' →
      (X' = V.1 ∧ Y' = W.1) ∨ (X' = W.1 ∧ Y' = V.1) ∨ (X' = X ∧ Y' = Y) ∨ (X' = Y ∧ Y' = X)) →
    c ∉ V.1 → c ∉ W.1 → (∀ x : Fin n, cycSucc x = c → x ∈ Y) → cycSucc c ∈ Y →
    ((SG n k).deleteEdges {s(V, W)}).Colorable (n - 2 * k + 1)

/-- Lemma 5.1 relative to the named input `premise_LS n k`: under the hypotheses of `stmt_lemma51` (in the same
formal reading), the edge `VW` is critical. -/
def stmt_lemma51_critical : Prop :=
  ∀ (n k : ℕ) (V W : SGVert n k) (X Y : Finset (Fin n)) (c : Fin n), premise_LS n k → (SG n k).Adj V W →
    IsSpecialPair k V.1 W.1 X Y →
    (∀ X' Y' : Finset (Fin n), IsSpecialPair k V.1 W.1 X' Y' →
      (X' = V.1 ∧ Y' = W.1) ∨ (X' = W.1 ∧ Y' = V.1) ∨ (X' = X ∧ Y' = Y) ∨ (X' = Y ∧ Y' = X)) →
    c ∉ V.1 → c ∉ W.1 → (∀ x : Fin n, cycSucc x = c → x ∈ Y) → cycSucc c ∈ Y →
    IsCriticalEdge (SG n k) s(V, W)

end SGCrit
