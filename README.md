# SGCrit — Lean 4 check of "Edges at regular vertices of Schrijver graphs are critical"

A Lean 4 / Mathlib formalization of Theorem 1.1 of the note below, with its proof through Lemma 3.1, and a check of
Example 2.2.

> Tejasvi Singh Tomar, *Edges at regular vertices of Schrijver graphs are critical* (2026). Zenodo `10.5281/zenodo.25524987` (concept DOI `10.5281/zenodo.25524986`).

Theorem, lemma and example numbers refer to that note. The Lean statements were compared with the version whose
`main.tex` has sha256 `8d6f756abbd2fc881c1cfbfd854db640c0a359f0e4f520a4c3b86702c8ebb64d`.

License: Apache-2.0 (see `LICENSE`).

## Results

The cycle `C_n` has vertex set `Fin n = {0, …, n−1}`; the note's `[n] = {1, …, n}` corresponds via `i ↦ i − 1`.
The vertices of the Schrijver graph `SG(n,k)` are the independent `k`-subsets of `C_n`, and two vertices are
adjacent when they are disjoint. A vertex `V` is regular if it meets every three cyclically consecutive elements.
These definitions are in `SGCrit/Spec.lean`.

- **Theorem 1.1, colouring part (with no named input)**: `SGCrit.colouring : SGCrit.stmt_colouring`. If `V` is a regular
  vertex of `SG(n,k)` and `VW` is an edge, then `SG(n,k) − VW` has a proper colouring with `n − 2k + 1` colours.
  There is no hypothesis on `n` and `k` beyond the existence of the edge; the case `n = 2k` is included.
- **Theorem 1.1 (criticality)**: `SGCrit.critical : SGCrit.stmt_critical`. Under the named input
  `premise_LS n k`, that is `χ(SG(n,k)) ≥ n − 2k + 2`, every edge `VW` of `SG(n,k)` with `V` regular satisfies
  `χ(SG(n,k) − VW) < χ(SG(n,k))`. `SGCrit.critical_of_SchrijverBound` gives the same for all `n, k` under the
  global named input `SchrijverBound` (`premise_LS n k` for all `n ≥ 2k ≥ 2`).
- **Example 2.2**: `SGCrit.Example.example_2_2`. In `SG(9,3)` with `V = {1,4,7}` and `W = {2,6,9}`, the special
  edge `{X, Y}` with `X = {1,4,6}`, `Y = {2,7,9}` has `c_e = 5` of type B and `Z_e = Y`.

The named input is the lower bound of Lovász (1978) for Kneser graphs, shown by Schrijver (1978) to hold for
`SG(n,k)`. Its proof is topological and is not part of Mathlib; it is not proved here. The colouring part has no
named input.

`#print axioms` for `colouring`, `critical`, `critical_of_SchrijverBound`, `Edge.key` (Lemma 3.1),
`Edge.colour_proper` and `Example.example_2_2` reports `[propext, Classical.choice, Quot.sound]`
(`AxiomsCheck/SGCritAxioms.lean`).

## How the proof follows the note

- `SGCrit/Structure.lean`: Section 2. Each gap of `V` meets `W` exactly once (by counting), which gives (S1),
  (S2) and (S5), the types A and B, and the map `π` of Claim 4.
- `SGCrit/Special.lean`: special edges, `c_e` and `Z_e`, and (P1) and (P3) in the form used by Lemma 3.1. Here
  `c_e + 1` is defined as `min (X Δ V)`. This equals `min Q_e`, which follows from the remark after the
  definition of `c_e` in Section 2 of the note: `min Q_e = min(a, b)` with `a = min(X \ V)` and `b = min(Y \ W)`,
  and `V \ X = Y \ W`. The components of `C_n[V ∪ W]` are not formalised.
- `SGCrit/Colouring.lean`: the colouring `f` of Section 3, with "blocked" and "largest element that is not
  blocked" as in the note, and the proof of Theorem 1.1 from Lemma 3.1.
- `SGCrit/Key.lean`: Lemma 3.1 through Claims 1–4. The counts to the right of `c_1` in Claims 1 and 2 use `|Z| = k`
  and the agreement of `Z` with `V` or `W` before `c_1`, so (P2) is not needed. Claim 4 is proved for every element
  of `D`.
- `SGCrit/Main.lean`: the rotation that puts `1` into `V`, and the final statements.

Not formalised: Remark 4.1 (at the end of Section 4), and the computations reported in the abstract and in Section 5
(the `SG(18,6)` and `SG(12,4)` examples, the checks for `n ≤ 27`, and the SAT runs). These are not used in the
proof of Theorem 1.1.

## Building

Lean `v4.35.0` (`lean/lean-toolchain`) and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`.
The recorded build did not use `lake`: it compiled each file directly with `lean`, in the dependency order of
`lean/BUILD_ORDER.txt`, against a prebuilt Mathlib at that commit, with no errors and no warnings (compiler
output in `build_final/`). `lean/lakefile.toml` is provided for convenience (`lake exe cache get && lake build`).
The waves were:

```
SGCrit/Spec, SGCrit/Basic, SGCrit/Structure, SGCrit/Count, SGCrit/Key, SGCrit/Special,
SGCrit/Colouring + SGCrit/Example, SGCrit/Main, SGCrit, AxiomsCheck/SGCritAxioms
```

## Review

The statements and proofs were reviewed by an independent auditor that did not write the code
(`audits/AUDIT_1.md`, with the response `audits/AUDIT_1_RESPONSE.md`).

## Acknowledgement

Generative AI tools were used to write code, run analyses and draft text; the author directed the work and takes
full responsibility for its content. The audit reports in `audits/` are independent readings of the Lean sources
against the note by AI agents that did not write the code.
