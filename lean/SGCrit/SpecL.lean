import SGCrit.SpecF
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.Bounds.Basic

/-!
# Statements: an ordered version of Schrijver's theorem (Theorem 1.6, Corollary 1.7 and Section 10 of version 7 of the note)

For disjoint `k`-subsets `A` and `B` of an ordered set with `min A < min B` the note writes `A → B` if, in the increasing order
of `A ∪ B`, no two elements of `B` are neighbours before the last element of `A`. The graph `LG(n,k)` has the vertices of the
Schrijver graph `SG(n,k)`, and `A` and `B` are adjacent if `A → B` or `B → A`. It is a spanning subgraph of `SG(n,k)`.

* `Arrow A B`: the relation `A → B`, for finite subsets of any linear order.
* `LG n k`: the graph `LG(n,k)`, on the vertices of `SG(n,k)` in the numbering `1, …, n` (`SGCrit.QGXG.Vtx`).
* `stmt_lg_chromatic`: the first statement of Theorem 1.6: `χ(LG(n,k)) = n - 2k + 2` for `n ≥ 2k ≥ 2`.
* `stmt_lg_circular`: the second statement of Theorem 1.6: if `n` is even, the circular chromatic number of `LG(n,k)` is also
  `n - 2k + 2`. `stmt_thm16` is Theorem 1.6: both statements together.
* `stmt_cor17`: Corollary 1.7: for `k, t ≥ 1`, if the `k`-subsets of an ordered set with `t + 2k - 1` elements are coloured with `t`
  colours, then there are disjoint sets `A` and `B` of the same colour with `A → B`.
* `stmt_lg_zigzag`: Proposition 10.7: for every proper colouring, `LG(n,k)` has `n - 2k + 2` vertices of different colours such that
  two of them are adjacent if their places in the order of the colours have different parity.
* `stmt_lg_local`: Corollary 10.8 (1): the local chromatic number of `LG(n,k)` is at least `⌈(n - 2k + 2)/2⌉ + 1`.

They have no named input. They are proved in `SGCrit.Ordered.Bound`, `SGCrit.Ordered.Circular`, `SGCrit.Ordered.Ramsey` and
`SGCrit.Ordered.Zigzag`. The first statement of Lemma 10.4 (Tucker's lemma) is `SGCrit.Ordered.tucker_int`, the second one (Fan's
lemma) `SGCrit.Ordered.fan_int`, and Lemma 10.3, for the sets that the proof uses, is `SGCrit.Ordered.arrow_vs`. Not formalized:
Lemmas 10.1 to 10.3 as stated in the note, Remark 10.6 and Propositions 10.9 to 10.12.

For `k = 2` the first statement of Theorem 1.6 and Corollary 1.7 are Lemma 3.7 and Theorem 2.11 of J. Barát, A. Gyárfás and G. Tóth,
*Monochromatic spanning trees and matchings in ordered complete graphs*, J. Graph Theory 105 (2024) 523–541 (numbered as in
arXiv:2210.10135v2). For the Kneser graphs `KG(n,k)`, Proposition 10.7 is due to K. Fan (Pacific J. Math. 98 (1982) 323–325); for
`SG(n,k)` it is a case of the zig-zag theorem of G. Simonyi and G. Tardos (Combinatorica 26 (2006) 587–626), who also proved the
bound for the local chromatic number. For `KG(n,k)` and `SG(n,k)` with even `n` the circular chromatic number was determined by F.
Meunier (J. Graph Theory 49 (2005) 257–261) and by Simonyi and Tardos, and for `KG(n,k)` with any `n` by P.-A. Chen (J. Combin. Theory
Ser. A 118 (2011) 1062–1071).
-/

namespace SGCrit.Ordered

open SGCrit.QGXG (Vtx)

/-- The relation `A → B`: the sets are disjoint, some element of `A` is smaller than all elements of `B` (that is,
`min A < min B`), and if `b < b'` are elements of `B` with no element of `A` or `B` strictly between them, then `b` is larger than
all elements of `A`. -/
def Arrow {α : Type*} [LinearOrder α] (A B : Finset α) : Prop :=
  Disjoint A B ∧ (∃ a ∈ A, ∀ b ∈ B, a < b) ∧
    ∀ b ∈ B, ∀ b' ∈ B, b < b' → (∀ z, z ∈ A ∨ z ∈ B → ¬ (b < z ∧ z < b')) → ∀ a ∈ A, a < b

theorem not_arrow_self {α : Type*} [LinearOrder α] (A : Finset α) : ¬ Arrow A A := by
  rintro ⟨h, ⟨a, ha, -⟩, -⟩
  exact Finset.disjoint_left.mp h ha ha

/-- The graph `LG(n,k)`: the vertices are those of `SG(n,k)`, and `A` and `B` are adjacent if `A → B` or `B → A`. -/
def LG (n k : ℕ) : SimpleGraph (Vtx n k) where
  Adj A B := Arrow A.1 B.1 ∨ Arrow B.1 A.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun A h => h.elim (not_arrow_self A.1) (not_arrow_self A.1)⟩

/-- **Theorem 1.6 of the note, first statement**: `χ(LG(n,k)) = n - 2k + 2` for all `n ≥ 2k ≥ 2` (with no named input). -/
def stmt_lg_chromatic : Prop :=
  ∀ n k : ℕ, 1 ≤ k → 2 * k ≤ n → (LG n k).chromaticNumber = ((n - 2 * k + 2 : ℕ) : ℕ∞)

/-- `f` maps the vertices of `G` to `[0, r)` such that `1 ≤ |f u - f v| ≤ r - 1` for every edge `uv`. As in the note, the circular
chromatic number of `G` is the least real number `r` for which there is such a map. -/
def IsCircular {V : Type*} (G : SimpleGraph V) (r : ℝ) (f : V → ℝ) : Prop :=
  (∀ v, 0 ≤ f v ∧ f v < r) ∧ ∀ u v, G.Adj u v → 1 ≤ |f u - f v| ∧ |f u - f v| ≤ r - 1

/-- **Theorem 1.6 of the note, second statement**: if `n ≥ 2k ≥ 2` and `n` is even, then the circular chromatic number of `LG(n,k)`,
the least `r` with a map as in `IsCircular`, is `n - 2k + 2` (with no named input). -/
def stmt_lg_circular : Prop :=
  ∀ n k : ℕ, 1 ≤ k → 2 * k ≤ n → Even n →
    IsLeast {r : ℝ | ∃ f : Vtx n k → ℝ, IsCircular (LG n k) r f} ((n - 2 * k + 2 : ℕ) : ℝ)

/-- **Theorem 1.6 of the note** (with no named input). -/
def stmt_thm16 : Prop := stmt_lg_chromatic ∧ stmt_lg_circular

/-- **Corollary 1.7 of the note**: let `S` be a set of `t + 2k - 1` elements of a linear order, `k, t ≥ 1`, and let `c` colour its
`k`-subsets with `t` colours (values of `c` on other sets do not matter). Then there are disjoint `k`-subsets `A` and `B` of `S`
of the same colour with `A → B` (with no named input). -/
def stmt_cor17.{u} : Prop :=
  ∀ (α : Type u) [LinearOrder α] (S : Finset α) (k t : ℕ), 1 ≤ k → 1 ≤ t → S.card = t + 2 * k - 1 →
    ∀ c : Finset α → Fin t, ∃ A B : Finset α, A ⊆ S ∧ B ⊆ S ∧ A.card = k ∧ B.card = k ∧ Disjoint A B ∧ c A = c B ∧ Arrow A B

/-- **Proposition 10.7 of the note**: let `n ≥ 2k ≥ 2` and `t = n - 2k + 2`, and let `c` be a proper colouring of `LG(n,k)` with natural
numbers. Then there are vertices `w 0, …, w (t - 1)` with `c (w 0) < c (w 1) < ⋯ < c (w (t - 1))` such that `w i` and `w j` are adjacent
whenever `i - j` is odd (with no named input). -/
def stmt_lg_zigzag : Prop :=
  ∀ n k : ℕ, 1 ≤ k → 2 * k ≤ n → ∀ c : Vtx n k → ℕ, (∀ A B, (LG n k).Adj A B → c A ≠ c B) →
    ∃ w : ℕ → Vtx n k, (∀ i j, i < j → j < n - 2 * k + 2 → c (w i) < c (w j)) ∧
      ∀ i j, i < n - 2 * k + 2 → j < n - 2 * k + 2 → (i + j) % 2 = 1 → (LG n k).Adj (w i) (w j)

/-- **Corollary 10.8 (1) of the note**: let `n ≥ 2k ≥ 2` and `t = n - 2k + 2`. The local chromatic number of `LG(n,k)` is at least
`⌈t/2⌉ + 1`, that is, for every proper colouring there is a vertex `A` such that at least `⌈t/2⌉ + 1` colours occur among `A` and its
neighbours (with no named input). -/
def stmt_lg_local : Prop :=
  ∀ n k : ℕ, 1 ≤ k → 2 * k ≤ n → ∀ c : Vtx n k → ℕ, (∀ A B, (LG n k).Adj A B → c A ≠ c B) →
    ∃ A : Vtx n k, (((n - 2 * k + 3) / 2 + 1 : ℕ) : ℕ∞) ≤ Set.encard {m : ℕ | ∃ B : Vtx n k, (B = A ∨ (LG n k).Adj A B) ∧ c B = m}

end SGCrit.Ordered
