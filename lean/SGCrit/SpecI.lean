import SGCrit.SpecC
import SGCrit.SpecD
import SGCrit.Spec5

/-!
# Statements: the results of the note with no named input

The lower bound of Lovász and Schrijver (`premise_LS n k`, `SchrijverBound`) and Theorem 20 of Simonyi and Tardos
(`premise_ST20 n k`) were named inputs in versions 1 to 3 of this record; versions 4 to 7 derive them from the Borsuk graph
bound (`BorsukGraphBound`, an equivalent form of the Borsuk–Ulam theorem). Both are proved here with no named input, by a
combinatorial argument (`SGCrit.Fan`), so that the results that used them have no named input either.

* `SchrijverBound` (`SGCrit.Spec`), proved as `SGCrit.Fan.schrijver`, and `stmt_sg_chromatic`:
  `χ(SG(n,k)) = n - 2k + 2` for `n ≥ 2k ≥ 2` (Schrijver 1978; he also proved that `SG(n,k)` is vertex-critical, which is not
  stated here).
* `stmt_ST20_strong_all`, `stmt_ST20_chromatic_all`: [ST20, Theorem 20], second part: after deleting all non-interlacing
  edges at one vertex the chromatic number is still `n - 2k + 2`; `stmt_ST20_all`: no non-interlacing edge is critical.
* `stmt_critical_all`, `stmt_thm12_all`, `stmt_thm13_all`: Theorems 1.1, 1.2 and 1.3 of the note.
* `stmt_thm14_all d`: the statement of the first sentence of Theorem 1.4 of the note, for this `d`. Version 7 of the note has
  `d = 5, 6, 7`; the statement is also proved for `d = 8` (`SGCrit.D8All`).
* `stmt_lemma51_critical_all`, `stmt_lemma61_critical_all`, `stmt_lemma62_critical_all`: Lemmas 5.1, 6.1 and 6.2,
  criticality.
* `stmt_lemmaC_all`: the contraction lemma (Lemma 7.1), criticality.
* `stmt_example124_all`: the example in `SG(12,4)` of Section 11 (Section 10 in versions 5 and 6 of the note): the edge is
  critical.

They are proved in `SGCrit.Fan.Thms`, from the lower bound `SGCrit.Fan.not_colorable` (`SGCrit.Fan.Bound`).
-/

namespace SGCrit

/-- Schrijver's theorem (1978), the chromatic number: `χ(SG(n,k)) = n - 2k + 2` for `n ≥ 2k ≥ 2`. -/
def stmt_sg_chromatic : Prop :=
  ∀ n k : ℕ, 1 ≤ k → 2 * k ≤ n → (SG n k).chromaticNumber = ((n - 2 * k + 2 : ℕ) : ℕ∞)

/-- [ST20, Theorem 20], second part, lower bound: for `n ≥ 2k ≥ 2` and every vertex `V₀` of `SG(n,k)`, deleting all
non-interlacing edges at `V₀` leaves a graph with no proper colouring with `n - 2k + 1` colours. -/
def stmt_ST20_strong_all : Prop :=
  ∀ n k : ℕ, 1 ≤ k → 2 * k ≤ n → ∀ V₀ : SGVert n k, ¬ (SGminus n k V₀).Colorable (n - 2 * k + 1)

/-- [ST20, Theorem 20], second part: for `n ≥ 2k ≥ 2` and every vertex `V₀` of `SG(n,k)`, the graph obtained by deleting
all non-interlacing edges at `V₀` has chromatic number `n - 2k + 2`. -/
def stmt_ST20_chromatic_all : Prop :=
  ∀ n k : ℕ, 1 ≤ k → 2 * k ≤ n → ∀ V₀ : SGVert n k,
    (SGminus n k V₀).chromaticNumber = ((n - 2 * k + 2 : ℕ) : ℕ∞)

/-- [ST20, Theorem 20]: no non-interlacing edge of `SG(n,k)` is critical, for all `n` and `k`. -/
def stmt_ST20_all : Prop :=
  ∀ n k : ℕ, premise_ST20 n k

/-- **Theorem 1.1** with no named input: every edge `VW` of `SG(n,k)` with `V` regular is critical. -/
def stmt_critical_all : Prop :=
  ∀ (n k : ℕ) (V W : SGVert n k), IsRegular V.1 → (SG n k).Adj V W → IsCriticalEdge (SG n k) s(V, W)

/-- **Theorem 1.2** with no named input: for every `k ≥ 1`, an edge of `SG(2k+3,k)` is critical if and only if it is
interlacing. -/
def stmt_thm12_all : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ V W : SGVert (2 * k + 3) k, (SG (2 * k + 3) k).Adj V W →
    (IsCriticalEdge (SG (2 * k + 3) k) s(V, W) ↔ Interlacing V.1 W.1)

/-- **Theorem 1.3** with no named input: for every `k ≥ 3`, an edge of `SG(2k+4,k)` is critical if and only if it is
interlacing. -/
def stmt_thm13_all : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ V W : SGVert (2 * k + 4) k, (SG (2 * k + 4) k).Adj V W →
    (IsCriticalEdge (SG (2 * k + 4) k) s(V, W) ↔ Interlacing V.1 W.1)

/-- **Theorem 1.4**, first sentence, for this `d`, with no named input: for `k > ⌊d/2⌋`, an edge of `SG(2k+d,k)` is
critical if and only if it is interlacing. -/
def stmt_thm14_all (d : ℕ) : Prop :=
  ∀ k, d / 2 < k → ∀ V W : SGVert (2 * k + d) k, (SG (2 * k + d) k).Adj V W →
    (IsCriticalEdge (SG (2 * k + d) k) s(V, W) ↔ Interlacing V.1 W.1)

/-- Lemma 5.1, criticality, with no named input: under the hypotheses of `stmt_lemma51` the edge `VW` is critical. -/
def stmt_lemma51_critical_all : Prop :=
  ∀ (n k : ℕ) (V W : SGVert n k) (X Y : Finset (Fin n)) (c : Fin n), (SG n k).Adj V W →
    IsSpecialPair k V.1 W.1 X Y →
    (∀ X' Y' : Finset (Fin n), IsSpecialPair k V.1 W.1 X' Y' →
      (X' = V.1 ∧ Y' = W.1) ∨ (X' = W.1 ∧ Y' = V.1) ∨ (X' = X ∧ Y' = Y) ∨ (X' = Y ∧ Y' = X)) →
    c ∉ V.1 → c ∉ W.1 → (∀ x : Fin n, cycSucc x = c → x ∈ Y) → cycSucc c ∈ Y →
    IsCriticalEdge (SG n k) s(V, W)

/-- Lemma 6.1 as stated in the note, criticality, with no named input: under `Lemma61Hyp` the edge `VW` is critical. -/
def stmt_lemma61_critical_all : Prop :=
  ∀ (n k : ℕ) (V W : SGVert n k) (ι : Type) (Z Y : ι → Finset (Fin n)) (col : ι → Fin n),
    Lemma61Hyp n k V W ι Z Y col → IsCriticalEdge (SG n k) s(V, W)

/-- Lemma 6.2 in general position, criticality, with no named input: under the hypotheses of `stmt_lemma62_general` the
edge `VW` is critical. -/
def stmt_lemma62_critical_all : Prop :=
  ∀ (k : ℕ) (V W : SGVert (2 * k + 4) k) (a b : Fin (2 * k + 4)),
    (SG (2 * k + 4) k).Adj V W → Interlacing V.1 W.1 →
    (∀ x : Fin (2 * k + 4), x ∉ V.1 ∪ W.1 ↔ (x = a ∨ x = cycSucc a ∨ x = b ∨ x = cycSucc b)) →
    2 ≤ fwd (cycSucc a) b → (fwd (cycSucc a) b - 1) % 2 = 0 → (fwd (cycSucc b) a - 1) % 2 = 0 →
    4 ≤ fwd (cycSucc b) a - 1 →
    IsCriticalEdge (SG (2 * k + 4) k) s(V, W)

/-- The contraction lemma (Lemma 7.1), criticality, with no named input: under the hypotheses of `stmt_lemmaC` (`x ∈ V`,
`x + 2 ∈ V`, `x + 1 ∈ W`, and `V'`, `W'` are `V ∖ {x}` and `W ∖ {x + 1}` read in `C_{n-2}`), if `V'W'` is critical in
`SG(n-2,k-1)`, then `VW` is critical in `SG(n,k)`. -/
def stmt_lemmaC_all : Prop :=
  ∀ (n k : ℕ) (V W : SGVert n k) (x : Fin n) (V' W' : SGVert (n - 2) (k - 1)), 2 ≤ k → 2 * k + 1 ≤ n →
    (SG n k).Adj V W → x ∈ V.1 → cycSucc x ∈ W.1 → cycSucc (cycSucc x) ∈ V.1 →
    V'.1 = pre x V.1 → W'.1 = pre x W.1 →
    IsCriticalEdge (SG (n - 2) (k - 1)) s(V', W') → IsCriticalEdge (SG n k) s(V, W)

/-- The example in `SG(12,4)` of Section 11 (Section 10 in versions 5 and 6 of the note), with no named input: the edge `VW`
is critical. -/
def stmt_example124_all : Prop :=
  IsCriticalEdge (SG 12 4) s(ex124V, ex124W)

end SGCrit
