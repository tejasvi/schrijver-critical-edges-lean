import SGCrit.Spec4

/-!
# Statements: Corollary 7.3 and Theorem 1.4 of the note, version 4

Version 4 of the note (*Critical edges of Schrijver graphs*) proves, with computer assistance, that for
`d ∈ {5, 6, 7}` and every `k > ⌊d/2⌋`, an edge of `SG(2k+d,k)` is critical if and only if it is interlacing
(Theorem 1.4, first sentence). Its proof applies Corollary 7.3 (level form of the contraction lemma, Lemma 7.1) to
finitely many explicit colourings.

* `stmt_cor73`: Corollary 7.3 in colouring form, for edges: for `d ≥ 1` and `K ≥ 2`, if, for every interlacing edge
  `VW` of `SG(2K+d,K)`,
  and for every `k > K` and every interlacing edge `VW` of `SG(2k+d,k)` all of whose components have at most two
  elements, `SG - VW` has a proper colouring with `d + 1` colours, then so does `SG(2k+d,k) - VW` for every `k ≥ K`
  and every interlacing edge `VW` (with no named input).
* `stmt_thm14_colouring d`: the colouring part of Theorem 1.4 (the "if" direction): for every `k > ⌊d/2⌋` and every
  interlacing edge `VW` of `SG(2k+d,k)`, the graph `SG(2k+d,k) - VW` has a proper colouring with `d + 1` colours (with
  no named input).
* `stmt_thm14_BU d`: Theorem 1.4, first sentence, for this `d`, with the Borsuk graph bound as the only named input.

They are proved for `d = 5, 6, 7` (`thm14_colouring_5`, `_6`, `_7` and `thm14_BU_5`, `_6`, `_7`;
`thm14_colouring_567` and `thm14_BU_567` collect the three), and `stmt_cor73` is proved as `cor73`. Record version 11 also
proves `stmt_thm14_colouring 8` (`thm14_colouring_8`, `SGCrit.D8Thm`); the rest of this paragraph is about `d = 5, 6, 7`. The finite
checks are organised differently from Section 8 of the note: at the level `k = K` the Lean proof checks a colouring
for every interlacing edge with `0 ∈ V` (for `d = 6, 7`, for one edge in each rotation class), instead of colouring a
few shapes and covering the others by Corollary 7.2 from lower levels. Corollary 7.2 is used only inside the
induction of `corL`, and Corollary 7.4 is not formalized. The colourings for `d = 7` and five for `d = 6` were
obtained from the colourings in the note's ancillary files by rotations and reflections of the cycle, and one for
`d = 6` by the map of Lemma 7.1 from a colouring of `SG(12,3) - V'W'`; all colourings are checked in the kernel.

The second sentence of Theorem 1.4 (for `k = ⌊d/2⌋` some interlacing edge is not critical) is stated in
`SGCrit.SpecE`; for `d = 5` (the note cites [ST20, Theorem 26]) it is proved in `SGCrit.D5W`, and for `d = 6, 7`, where
it rests on unsatisfiable SAT instances whose LRAT proofs were checked outside Lean, it is not formalized.

Since version 8 the Borsuk graph bound is not needed for the first sentence of Theorem 1.4: see `SGCrit.SpecI`.
-/

namespace SGCrit

/-- All components of `C_n[V ∪ W]`, the subgraph of `C_n` induced by `V ∪ W`, have at most two elements; for `d ≥ 1`
this means that no three cyclically consecutive positions lie in `V ∪ W`. -/
def AllCompSmall {n : ℕ} (V W : Finset (Fin n)) : Prop :=
  ∀ x : Fin n, ¬ ((x ∈ V ∨ x ∈ W) ∧ (cycSucc x ∈ V ∨ cycSucc x ∈ W) ∧
    (cycSucc (cycSucc x) ∈ V ∨ cycSucc (cycSucc x) ∈ W))

/-- Corollary 7.3 (level form), colouring form, with no named input. -/
def stmt_cor73 : Prop :=
  ∀ d K : ℕ, 1 ≤ d → 2 ≤ K →
    (∀ V W : SGVert (2 * K + d) K, (SG (2 * K + d) K).Adj V W → Interlacing V.1 W.1 →
      ((SG (2 * K + d) K).deleteEdges {s(V, W)}).Colorable (d + 1)) →
    (∀ k, K < k → ∀ V W : SGVert (2 * k + d) k, (SG (2 * k + d) k).Adj V W → Interlacing V.1 W.1 →
      AllCompSmall V.1 W.1 → ((SG (2 * k + d) k).deleteEdges {s(V, W)}).Colorable (d + 1)) →
    ∀ k, K ≤ k → ∀ V W : SGVert (2 * k + d) k, (SG (2 * k + d) k).Adj V W → Interlacing V.1 W.1 →
      ((SG (2 * k + d) k).deleteEdges {s(V, W)}).Colorable (d + 1)

/-- Theorem 1.4, colouring part (the "if" direction; with no named input): for `k > ⌊d/2⌋` and every interlacing
edge `VW` of `SG(2k+d,k)`, the graph `SG(2k+d,k) - VW` has a proper colouring with `d + 1` colours. -/
def stmt_thm14_colouring (d : ℕ) : Prop :=
  ∀ k, d / 2 < k → ∀ V W : SGVert (2 * k + d) k, (SG (2 * k + d) k).Adj V W → Interlacing V.1 W.1 →
    ((SG (2 * k + d) k).deleteEdges {s(V, W)}).Colorable (d + 1)

/-- Theorem 1.4, first sentence, with the Borsuk graph bound as the only named input: for `k > ⌊d/2⌋`, an edge of
`SG(2k+d,k)` is critical if and only if it is interlacing. -/
def stmt_thm14_BU (d : ℕ) : Prop :=
  BorsukGraphBound → ∀ k, d / 2 < k → ∀ V W : SGVert (2 * k + d) k, (SG (2 * k + d) k).Adj V W →
    (IsCriticalEdge (SG (2 * k + d) k) s(V, W) ↔ Interlacing V.1 W.1)

end SGCrit
