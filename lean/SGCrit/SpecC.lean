import SGCrit.Spec5

/-!
# Statements: the contraction lemma (Lemma 7.1 of the note, version 4)

Lemma 7.1 of the note (version 4), a contraction lemma for critical edges of Schrijver graphs. Let `k ≥ 2`,
`n ≥ 2k + 1`, and let `VW` be an edge of `SG(n,k)` with `x, x + 2 ∈ V` and
`x + 1 ∈ W`. The cycle `C_{n-2}` is `C_n` with `x` and `x + 1` removed, in the induced cyclic order; here it is
relabelled by `relab x : i ↦ x + 2 + i (mod n)`, so that `x + 2` becomes `0` and `x - 1` becomes `n - 3`. Put
`V' = V ∖ {x}` and `W' = W ∖ {x + 1}`, read in `C_{n-2}` (`pre x`).

* `stmt_lemmaC` (with no named input): `V'W'` is an edge of `SG(n-2,k-1)`; there is a homomorphism
  `φ : SG(n,k) → SG(n-2,k-1)` with `φ(A) ⊆ A` for every vertex `A`, under which `VW` is the only edge mapped onto
  `V'W'`; and every proper colouring of `SG(n-2,k-1) - V'W'` with `m` colours gives one of `SG(n,k) - VW`.
* `stmt_lemmaC_critical`: relative to the named input `premise_LS n k`, if `V'W'` is critical then `VW` is critical.
* `stmt_lemmaC_BU`: the same with the Borsuk graph bound as the only named input.

Since version 8 these named inputs are not needed: see `SGCrit.SpecI`.
-/

namespace SGCrit

/-- The relabelling of `C_n` with `x` and `x + 1` removed as `C_{n-2}`: `i ↦ x + 2 + i (mod n)`. -/
def relab {n : ℕ} (x : Fin n) (i : Fin (n - 2)) : Fin n :=
  ⟨(i.val + x.val + 2) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)⟩

/-- A set `S ⊆ C_n` read in `C_{n-2}`: the positions `i` with `relab x i ∈ S`. -/
def pre {n : ℕ} (x : Fin n) (S : Finset (Fin n)) : Finset (Fin (n - 2)) :=
  Finset.univ.filter (fun i => relab x i ∈ S)

/-- The contraction lemma (Lemma 7.1), with no named input. -/
def stmt_lemmaC : Prop :=
  ∀ (n k : ℕ) (V W : SGVert n k) (x : Fin n), 2 ≤ k → 2 * k + 1 ≤ n → (SG n k).Adj V W →
    x ∈ V.1 → cycSucc x ∈ W.1 → cycSucc (cycSucc x) ∈ V.1 →
    ∃ (V' W' : SGVert (n - 2) (k - 1)) (φ : SG n k →g SG (n - 2) (k - 1)),
      V'.1 = pre x V.1 ∧ W'.1 = pre x W.1 ∧ (SG (n - 2) (k - 1)).Adj V' W' ∧
      (∀ A : SGVert n k, ∀ i ∈ (φ A).1, relab x i ∈ A.1) ∧
      (∀ A B : SGVert n k, (SG n k).Adj A B → s(φ A, φ B) = s(V', W') → s(A, B) = s(V, W)) ∧
      (∀ m : ℕ, ((SG (n - 2) (k - 1)).deleteEdges {s(V', W')}).Colorable m →
        ((SG n k).deleteEdges {s(V, W)}).Colorable m)

/-- The contraction lemma, criticality, relative to the named input `premise_LS n k`: if `V'W'` is critical in
`SG(n-2,k-1)`, then `VW` is critical in `SG(n,k)`. -/
def stmt_lemmaC_critical : Prop :=
  ∀ (n k : ℕ) (V W : SGVert n k) (x : Fin n) (V' W' : SGVert (n - 2) (k - 1)), 2 ≤ k → 2 * k + 1 ≤ n →
    premise_LS n k → (SG n k).Adj V W → x ∈ V.1 → cycSucc x ∈ W.1 → cycSucc (cycSucc x) ∈ V.1 →
    V'.1 = pre x V.1 → W'.1 = pre x W.1 →
    IsCriticalEdge (SG (n - 2) (k - 1)) s(V', W') → IsCriticalEdge (SG n k) s(V, W)

/-- The contraction lemma, criticality, with the Borsuk graph bound as its only named input. -/
def stmt_lemmaC_BU : Prop :=
  BorsukGraphBound →
  ∀ (n k : ℕ) (V W : SGVert n k) (x : Fin n) (V' W' : SGVert (n - 2) (k - 1)), 2 ≤ k → 2 * k + 1 ≤ n →
    (SG n k).Adj V W → x ∈ V.1 → cycSucc x ∈ W.1 → cycSucc (cycSucc x) ∈ V.1 →
    V'.1 = pre x V.1 → W'.1 = pre x W.1 →
    IsCriticalEdge (SG (n - 2) (k - 1)) s(V', W') → IsCriticalEdge (SG n k) s(V, W)

end SGCrit
