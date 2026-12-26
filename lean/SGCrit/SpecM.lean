import SGCrit.SpecI

/-!
# Statements: isolated positions outside `V ∪ W`, and the cases `d = 8` and `d = 9`

Let `VW` be an interlacing edge of `SG(n,k)`, `d = n - 2k` and `D = [n] \ (V ∪ W)`.

* `IsolatedD V W`: no two elements of `D` are cyclically consecutive. `HasArc t V W`: `V ∪ W` contains `t` cyclically consecutive positions,
  that is, some component of `C_n[V ∪ W]` has at least `t` elements (if `V ∪ W` is not the whole cycle).
* `stmt_long` (Theorem 4.2 of version 8 of the note): if no two elements of `D` are consecutive and some component of `C_n[V ∪ W]` has at
  least `d + 2` elements, then `VW` is critical. `stmt_long_colouring` is the colouring part: `SG(n,k) - VW` has a proper colouring with
  `d + 1` colours.
* `stmt_isolated` (Corollary 4.3 there): for every `d ≥ 1` and every `k > d(d + 1)/2`, every interlacing edge `VW` of `SG(2k+d,k)` such
  that no two elements of `D` are consecutive is critical. `stmt_isolated_colouring` is the colouring part.
* `stmt_thm14_all 8` (`SGCrit.SpecI`; Theorem 1.4 (i) of version 8 for `d = 8`): for every `k ≥ 5`, an edge of `SG(2k+8,k)` is critical if
  and only if it is interlacing. The colouring part is `stmt_thm14_colouring 8` (`SGCrit.SpecD`).
* `stmt_from d K`: for every `k ≥ K`, an edge of `SG(2k+d,k)` is critical if and only if it is interlacing; `stmt_from_colouring d K` is the
  colouring part. They are proved for `d = 9` and `K = 6`, the first sentence of Theorem 1.4 (iii) of version 8. (`stmt_from 8 5` says the
  same as `stmt_thm14_all 8`.)
* `stmt_nineteen_five` (the second sentence of Theorem 1.4 (iii)): an interlacing edge `VW` of `SG(19,5)` (`d = 9`, `k = 5`) is critical if
  some two elements of `D` are consecutive; `stmt_nineteen_five_colouring` is the colouring part. The other interlacing edges of `SG(19,5)`
  are the rotations of one edge (this is not proved in Lean); nothing is claimed about them.

All of them have no named input. They are proved in `SGCrit.Shape.LongThm`, `SGCrit.D8Thm`, `SGCrit.D8All`, `SGCrit.D9Thm` and
`SGCrit.D9All`.
-/

namespace SGCrit.Shape

variable {n : ℕ}

/-- No two positions outside `V ∪ W` are cyclically consecutive. -/
def IsolatedD (V W : Finset (Fin n)) : Prop := ∀ c : Fin n, c ∉ V ∪ W → cycSucc c ∈ V ∪ W

/-- `V ∪ W` contains `t` cyclically consecutive positions `x, x + 1, …, x + t - 1`. -/
def HasArc (t : ℕ) (V W : Finset (Fin n)) : Prop :=
  ∃ x : Fin n, ∀ j : ℕ, j < t → (⟨(x.val + j) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)⟩ : Fin n) ∈ V ∪ W

/-- Colouring part of `stmt_long` (with no named input). -/
def stmt_long_colouring : Prop :=
  ∀ (n k : ℕ) (V W : SGVert n k), (SG n k).Adj V W → Interlacing V.1 W.1 → IsolatedD V.1 W.1 → HasArc (n - 2 * k + 2) V.1 W.1 →
    ((SG n k).deleteEdges {s(V, W)}).Colorable (n - 2 * k + 1)

/-- An interlacing edge `VW` of `SG(n,k)` is critical if no two positions outside `V ∪ W` are cyclically consecutive and `V ∪ W` contains
`n - 2k + 2` cyclically consecutive positions (with no named input). -/
def stmt_long : Prop :=
  ∀ (n k : ℕ) (V W : SGVert n k), (SG n k).Adj V W → Interlacing V.1 W.1 → IsolatedD V.1 W.1 → HasArc (n - 2 * k + 2) V.1 W.1 →
    IsCriticalEdge (SG n k) s(V, W)

/-- Colouring part of `stmt_isolated` (with no named input). -/
def stmt_isolated_colouring : Prop :=
  ∀ d k : ℕ, 1 ≤ d → d * (d + 1) < 2 * k → ∀ V W : SGVert (2 * k + d) k, (SG (2 * k + d) k).Adj V W → Interlacing V.1 W.1 →
    IsolatedD V.1 W.1 → ((SG (2 * k + d) k).deleteEdges {s(V, W)}).Colorable (d + 1)

/-- For every `d ≥ 1` and every `k > d(d + 1)/2`, every interlacing edge `VW` of `SG(2k+d,k)` such that no two positions outside `V ∪ W` are
cyclically consecutive is critical (with no named input). -/
def stmt_isolated : Prop :=
  ∀ d k : ℕ, 1 ≤ d → d * (d + 1) < 2 * k → ∀ V W : SGVert (2 * k + d) k, (SG (2 * k + d) k).Adj V W → Interlacing V.1 W.1 →
    IsolatedD V.1 W.1 → IsCriticalEdge (SG (2 * k + d) k) s(V, W)

end SGCrit.Shape

namespace SGCrit

/-- Colouring part of `stmt_from` (with no named input). -/
def stmt_from_colouring (d K : ℕ) : Prop :=
  ∀ k, K ≤ k → ∀ V W : SGVert (2 * k + d) k, (SG (2 * k + d) k).Adj V W → Interlacing V.1 W.1 →
    ((SG (2 * k + d) k).deleteEdges {s(V, W)}).Colorable (d + 1)

/-- For every `k ≥ K`, an edge of `SG(2k+d,k)` is critical if and only if it is interlacing (with no named input). -/
def stmt_from (d K : ℕ) : Prop :=
  ∀ k, K ≤ k → ∀ V W : SGVert (2 * k + d) k, (SG (2 * k + d) k).Adj V W →
    (IsCriticalEdge (SG (2 * k + d) k) s(V, W) ↔ Interlacing V.1 W.1)

/-- Colouring part of `stmt_nineteen_five` (with no named input). -/
def stmt_nineteen_five_colouring : Prop :=
  ∀ V W : SGVert 19 5, (SG 19 5).Adj V W → Interlacing V.1 W.1 → ¬ Shape.IsolatedD V.1 W.1 →
    ((SG 19 5).deleteEdges {s(V, W)}).Colorable 10

/-- An interlacing edge `VW` of `SG(19,5)` is critical if some two positions outside `V ∪ W` are cyclically consecutive (with no named
input). -/
def stmt_nineteen_five : Prop :=
  ∀ V W : SGVert 19 5, (SG 19 5).Adj V W → Interlacing V.1 W.1 → ¬ Shape.IsolatedD V.1 W.1 → IsCriticalEdge (SG 19 5) s(V, W)

end SGCrit
