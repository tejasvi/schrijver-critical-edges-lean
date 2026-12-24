import SGCrit.Spec3
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Statements added in record version 4 (with version 3 of the note): named inputs from the Borsuk graph bound

Simonyi and Tardos [ST20, Section 4.1] derive both results that versions 1–3 take as named inputs from one
classical theorem, an equivalent form of the Borsuk–Ulam theorem ([ST20, Proposition 13]; Lovász):

* `borsukGraph d ε`: the Borsuk graph `B(d, ε)` [ST20, Definition 7]. Its vertices are the points of the unit sphere
  `S^d` of `ℝ^{d+1}`; two distinct points `x, y` are adjacent when `‖x + y‖ < ε`. (Definition 7 has no
  distinctness condition; this changes nothing for `ε ≤ 2` and only removes the loops that the literal definition
  has for `ε > 2`.)
* `BorsukGraphBound` (the named input of versions 4 to 7 of this record): `χ(B(d, ε)) ≥ d + 2` for every `d ≥ 0` and every
  `ε > 0`.
* `stmt_gale`: [ST20, Lemma 18] (the strong form of Gale's lemma shown by the proof of Lemma 3.5.1 in Matoušek's
  book, attributed there to an observation of Ziegler), with no named input: there are `d + 2k` points of `S^d` such
  that for every `x ∈ S^d` some interlacing edge `VW` of `SG(d+2k, k)` has all its points `x_i`, `i ∈ V`, in the
  open hemisphere around `x` and all `x_j`, `j ∈ W`, in the one around `-x`. This is stated for every `d ≥ 0`
  (Lemma 18 is stated for `d > 0`; the case `d = 0` is used by Proposition 19 when `n = 2k`).
* `stmt_schrijver`: Schrijver's lower bound (the named input `premise_LS n k` of versions 1–3 for all `n ≥ 2k ≥ 2`)
  from `BorsukGraphBound` ([ST20, Proposition 17]; obtained here from Proposition 19).
* `stmt_ST20_strong`: [ST20, Theorem 20], second part, from `BorsukGraphBound`: deleting all non-interlacing edges at
  one vertex `V₀` of `SG(n,k)` leaves a graph with no proper colouring with `n - 2k + 1` colours ([ST20,
  Proposition 19]). `stmt_ST20_chromatic`: its chromatic number is exactly `n - 2k + 2`, as Theorem 20 states.
* `stmt_ST20`: the named input `premise_ST20 n k` of versions 2 and 3 for all `n, k` from `BorsukGraphBound`.
* `stmt_critical_BU`, `stmt_thm12_BU`, `stmt_thm13_BU`: Theorems 1.1, 1.2 and 1.3 with `BorsukGraphBound` as their
  only named input.

Since version 8 none of these results needs the Borsuk graph bound: `SGCrit.SpecI` states them with no named input.
-/

namespace SGCrit

/-- The Euclidean space `ℝ^{d+1}`. -/
abbrev Euc (d : ℕ) : Type := EuclideanSpace ℝ (Fin (d + 1))

/-- The Borsuk graph `B(d, ε)` [ST20, Definition 7]: its vertices are the points of the unit sphere `S^d` of
`ℝ^{d+1}`, and two distinct points `x, y` are adjacent when `‖x + y‖ < ε`, that is, when `y` is `ε`-close to `-x`.
Definition 7 has no distinctness condition; this changes nothing for `ε ≤ 2` and only removes the loops that the
literal definition has for `ε > 2`. -/
def borsukGraph (d : ℕ) (ε : ℝ) : SimpleGraph (Metric.sphere (0 : Euc d) 1) where
  Adj x y := x ≠ y ∧ ‖(x : Euc d) + (y : Euc d)‖ < ε
  symm := ⟨fun x y h => ⟨h.1.symm,
    lt_of_eq_of_lt (congrArg (fun v : Euc d => ‖v‖) (add_comm (y : Euc d) (x : Euc d))) h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The named input of versions 4 to 7 of this record: [ST20, Proposition 13], an equivalent form of the Borsuk–Ulam
theorem (Lovász 1983):
for every `d ≥ 0` and every `ε > 0` the Borsuk graph `B(d, ε)` has chromatic number at least `d + 2`, that is, no
proper colouring with `d + 1` colours. It is not proved here, and since version 8 no result needs it (`SGCrit.SpecI`). -/
def BorsukGraphBound : Prop :=
  ∀ (d : ℕ) (ε : ℝ), 0 < ε → ¬ (borsukGraph d ε).Colorable (d + 1)

/-- [ST20, Lemma 18], with no named input: for `k ≥ 1` there are points `x_0, …, x_{d+2k-1}` of `S^d` such that for
every `x ∈ S^d` some interlacing edge `VW` of `SG(d+2k, k)` has `⟪x, x_i⟫ > 0` for all `i ∈ V` and `⟪-x, x_j⟫ > 0`
for all `j ∈ W` (the points of `V` lie in the open hemisphere around `x`, those of `W` in the one around `-x`). This is
stated for every `d ≥ 0`: Lemma 18 is stated for `d > 0`, and the case `d = 0` is used by Proposition 19 when
`n = 2k`. -/
def stmt_gale : Prop :=
  ∀ d k : ℕ, 1 ≤ k → ∃ pt : Fin (d + 2 * k) → Metric.sphere (0 : Euc d) 1,
    ∀ x : Metric.sphere (0 : Euc d) 1, ∃ V W : SGVert (d + 2 * k) k, (SG (d + 2 * k) k).Adj V W ∧
      Interlacing V.1 W.1 ∧ (∀ i ∈ V.1, 0 < inner ℝ (x : Euc d) (pt i : Euc d)) ∧
      (∀ j ∈ W.1, 0 < inner ℝ (-(x : Euc d)) (pt j : Euc d))

/-- Schrijver's theorem from the Borsuk graph bound ([ST20, Proposition 17]; obtained here from Proposition 19):
`χ(SG(n,k)) ≥ n - 2k + 2` for all
`n ≥ 2k ≥ 2`, the named input `premise_LS n k` of versions 1–3. -/
def stmt_schrijver : Prop :=
  BorsukGraphBound → SchrijverBound

/-- The graph obtained from `SG(n,k)` by deleting all non-interlacing edges at the vertex `V₀`. -/
def SGminus (n k : ℕ) (V₀ : SGVert n k) : SimpleGraph (SGVert n k) :=
  (SG n k).deleteEdges {e | ∃ W : SGVert n k, e = s(V₀, W) ∧ ¬ Interlacing V₀.1 W.1}

/-- [ST20, Theorem 20], second part, from the Borsuk graph bound ([ST20, Proposition 19]): for `n ≥ 2k ≥ 2` and
every vertex `V₀` of `SG(n,k)`, deleting all non-interlacing edges at `V₀` leaves a graph with no proper colouring
with `n - 2k + 1` colours (the lower bound in Theorem 20; `stmt_ST20_chromatic` adds the upper bound). -/
def stmt_ST20_strong : Prop :=
  BorsukGraphBound → ∀ n k : ℕ, 1 ≤ k → 2 * k ≤ n → ∀ V₀ : SGVert n k,
    ¬ (SGminus n k V₀).Colorable (n - 2 * k + 1)

/-- [ST20, Theorem 20], second part, as stated there: under the Borsuk graph bound, for `n ≥ 2k ≥ 2` and every vertex
`V₀` of `SG(n,k)`, the graph obtained by deleting all non-interlacing edges at `V₀` still has chromatic number
`n - 2k + 2`. -/
def stmt_ST20_chromatic : Prop :=
  BorsukGraphBound → ∀ n k : ℕ, 1 ≤ k → 2 * k ≤ n → ∀ V₀ : SGVert n k,
    (SGminus n k V₀).chromaticNumber = ((n - 2 * k + 2 : ℕ) : ℕ∞)

/-- [ST20, Theorem 20] from the Borsuk graph bound: no non-interlacing edge of `SG(n,k)` is critical, for all `n`
and `k` (the named input `premise_ST20 n k` of versions 2 and 3). -/
def stmt_ST20 : Prop :=
  BorsukGraphBound → ∀ n k : ℕ, premise_ST20 n k

/-- Theorem 1.1 with the Borsuk graph bound as its only named input: every edge `VW` of `SG(n,k)` with `V` regular
is critical. -/
def stmt_critical_BU : Prop :=
  BorsukGraphBound → ∀ (n k : ℕ) (V W : SGVert n k), IsRegular V.1 → (SG n k).Adj V W →
    IsCriticalEdge (SG n k) s(V, W)

/-- Theorem 1.2 with the Borsuk graph bound as its only named input: for every `k ≥ 1`, an edge of `SG(2k+3,k)` is
critical if and only if it is interlacing. -/
def stmt_thm12_BU : Prop :=
  BorsukGraphBound → ∀ k : ℕ, 1 ≤ k → ∀ V W : SGVert (2 * k + 3) k, (SG (2 * k + 3) k).Adj V W →
    (IsCriticalEdge (SG (2 * k + 3) k) s(V, W) ↔ Interlacing V.1 W.1)

/-- Theorem 1.3 with the Borsuk graph bound as its only named input: for every `k ≥ 3`, an edge of `SG(2k+4,k)` is
critical if and only if it is interlacing. -/
def stmt_thm13_BU : Prop :=
  BorsukGraphBound → ∀ k : ℕ, 3 ≤ k → ∀ V W : SGVert (2 * k + 4) k, (SG (2 * k + 4) k).Adj V W →
    (IsCriticalEdge (SG (2 * k + 4) k) s(V, W) ↔ Interlacing V.1 W.1)

end SGCrit
