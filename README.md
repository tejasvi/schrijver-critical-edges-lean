# SGCrit — Lean 4 check of "Edges at regular vertices of Schrijver graphs are critical"

A Lean 4 / Mathlib formalization of Theorems 1.1, 1.2 and 1.3 of the note below, with their proofs through Lemmas 3.1,
5.1, 6.1 (in the case of at most two colours, the case that the proof of Theorem 1.3 uses) and 6.2, and a check of
Example 2.2. The results that the note cites from the literature enter as named inputs.

> Tejasvi Singh Tomar, *Edges at regular vertices of Schrijver graphs are critical* (2026), version 3. Zenodo `10.5281/zenodo.25554282` (concept DOI, all versions: `10.5281/zenodo.25524986`).

Theorem, lemma and example numbers refer to that version of the note. The Lean statements were compared with the
version whose `main.tex` has sha256 `be3afb131986a3a2e08c76cb11b26c86a4bbe357c69c785b566fe30f27f6d30c`.

Version 3 of this record adds Section 6 of the note (Theorem 1.3 and Lemmas 6.1 and 6.2). The files of versions 1
and 2 are unchanged, except the root module `SGCrit.lean` and the axiom check, which now also cover the new modules.

License: Apache-2.0 (see `LICENSE`).

## Results

The cycle `C_n` has vertex set `Fin n = {0, …, n−1}`; the note's `[n] = {1, …, n}` corresponds via `i ↦ i − 1`.
The vertices of the Schrijver graph `SG(n,k)` are the independent `k`-subsets of `C_n`, and two vertices are
adjacent when they are disjoint. A vertex `V` is regular if it meets every three cyclically consecutive elements.
These definitions are in `SGCrit/Spec.lean`. An edge `XY` is interlacing if between any two elements of `X` (in
the cyclic order of `C_n`) there is an element of `Y`, and vice versa. For the two ends of an edge this says that the
elements of `X` and `Y` alternate along `C_n`, which is how the note states it. This definition, and the statements
of Section 5, are in `SGCrit/Spec2.lean`; the statements of Section 6 are in `SGCrit/Spec3.lean`.

- **Theorem 1.1, colouring part (with no named input)**: `SGCrit.colouring : SGCrit.stmt_colouring`. If `V` is a
  regular vertex of `SG(n,k)` and `VW` is an edge, then `SG(n,k) − VW` has a proper colouring with `n − 2k + 1`
  colours. There is no hypothesis on `n` and `k` beyond the existence of the edge; the case `n = 2k` is included.
- **Theorem 1.1 (criticality)**: `SGCrit.critical : SGCrit.stmt_critical`. Under the named input
  `premise_LS n k`, that is `χ(SG(n,k)) ≥ n − 2k + 2`, every edge `VW` of `SG(n,k)` with `V` regular satisfies
  `χ(SG(n,k) − VW) < χ(SG(n,k))`. `SGCrit.critical_of_SchrijverBound` gives the same for all `n, k` under the
  global named input `SchrijverBound` (`premise_LS n k` for all `n ≥ 2k ≥ 2`).
- **Theorem 1.2, colouring part (with no named input)**: `SGCrit.colouring5 : SGCrit.stmt_colouring5`. If `VW` is
  an interlacing edge of `SG(2k+3,k)`, then `SG(2k+3,k) − VW` has a proper colouring with `4` colours.
- **Theorem 1.2**: `SGCrit.thm12 : SGCrit.stmt_thm12`. For every `k ≥ 1`, under the named inputs
  `premise_LS (2k+3) k` and `premise_ST20 (2k+3) k`, an edge of `SG(2k+3,k)` is critical if and only if it is
  interlacing. The "only if" direction is the named input `premise_ST20 (2k+3) k` itself (in contrapositive
  form), as in the note, which cites [ST20, Theorem 20] for it. The "if" direction uses only
  `premise_LS (2k+3) k`.
- **Theorem 1.3, colouring part (with no named input)**: `SGCrit.colouring6 : SGCrit.stmt_colouring6`. For every
  `k ≥ 3`, if `VW` is an interlacing edge of `SG(2k+4,k)`, then `SG(2k+4,k) − VW` has a proper colouring with `5`
  colours.
- **Theorem 1.3**: `SGCrit.thm13 : SGCrit.stmt_thm13`. For every `k ≥ 3`, under the named inputs
  `premise_LS (2k+4) k` and `premise_ST20 (2k+4) k`, an edge of `SG(2k+4,k)` is critical if and only if it is
  interlacing. As for Theorem 1.2, the "only if" direction is the named input `premise_ST20 (2k+4) k` itself, and
  the "if" direction uses only `premise_LS (2k+4) k`.
- **Lemma 5.1**: `SGCrit.lemma51 : SGCrit.stmt_lemma51`, for every `n` and `k` and with no named input: if `VW` is an
  edge of `SG(n,k)`, `{X, Y}` is the only special edge other than `{V, W}`, and some `c ∉ V ∪ W` has `c − 1 ∈ Y`
  and `c + 1 ∈ Y`, then `SG(n,k) − VW` has a proper colouring with `n − 2k + 1` colours.
  `SGCrit.lemma51_critical : SGCrit.stmt_lemma51_critical` gives criticality under `premise_LS n k`. Formally,
  every special edge is `{V, W}` or `{X, Y}`; this also allows `{X, Y} = {V, W}`, so the statement slightly
  generalises the lemma. `c − 1 ∈ Y` is written as: every `x` with `cycSucc x = c` lies in `Y`.
- **Lemma 6.1, case of at most two colours**: `SGCrit.lemma61 : SGCrit.stmt_lemma61`, for every `n` and `k` and with
  no named input. The special edges `e_i = {Z_i, Y_i}` other than `{V, W}` receive colours `c_i ∉ V ∪ W` with
  `c_i − 1, c_i + 1 ∈ Y_i`, each `c_i` equal to `c` or `c'`; if `Y_i ∩ Y_j` has fewer than `k − 2` elements outside
  `N({c_i, c_j})` whenever `c_i ≠ c_j`, then `SG(n,k) − VW` has a proper colouring with `n − 2k + 1` colours. With at
  most two colours, these are exactly the sets `T` with at least two elements in the note's hypothesis. The proof of
  Theorem 1.3 uses Lemma 6.1 only in this case.
- **Lemma 6.2**: `SGCrit.lemma62 : SGCrit.stmt_lemma62`, with no named input, after a rotation that puts the run
  `{a, a+1}` of the lemma at the first two positions: if `VW` is an interlacing edge of `SG(2k+4,k)`, `D` consists of
  the runs `{0, 1}` and `{b, b+1}`, both components of `C_n[V ∪ W]` have even size, and the component ending at
  `n − 1` (the note's `a − 1`) has at least four elements, then `SG(2k+4,k) − VW` has a proper colouring with `5`
  colours. Rotations are automorphisms of `SG(n,k)` that preserve interlacing, and the proof of Theorem 1.3 applies
  the lemma after such a rotation.
- **Example 2.2**: `SGCrit.Example.example_2_2`. In `SG(9,3)` with `V = {1,4,7}` and `W = {2,6,9}`, the special
  edge `{X, Y}` with `X = {1,4,6}`, `Y = {2,7,9}` has `c_e = 5` of type B and `Z_e = Y`.

The named inputs are not proved here. `premise_LS n k` is the lower bound of Lovász (1978) for Kneser graphs, shown
by Schrijver (1978) to hold for `SG(n,k)`; its proof is topological and is not part of Mathlib.
`premise_ST20 n k` is Theorem 20 of Simonyi and Tardos (*On 4-chromatic Schrijver graphs: their structure,
non-3-colorability, and critical edges*, Acta Math. Hungar. 161 (2020); results are numbered as in
arXiv:1912.03724v1, as in the note) for `SG(n,k)`: an edge of `SG(n,k)` that is not interlacing is not critical;
it is used only for the "only if" directions of Theorems 1.2 and 1.3. The colouring parts have no named input.

`#print axioms` for `colouring`, `critical`, `critical_of_SchrijverBound`, `Edge.key` (Lemma 3.1),
`Edge.colour_proper`, `Example.example_2_2`, `colouring5`, `thm12`, `lemma51`, `lemma51_critical`,
`basic_colouring`, `Norm5.colorable`, `colouring6`, `thm13`, `lemma61`, `lemma62` and `Norm6.colorable` reports
`[propext, Classical.choice, Quot.sound]` (`AxiomsCheck/SGCritAxioms.lean`).

## How the proof follows the note

Theorem 1.1 (version 1 of this record):

- `SGCrit/Structure.lean`: Section 2. Each gap of `V` meets `W` exactly once (by counting), which gives (S1),
  (S2) and (S5), the types A and B, and the map `π` of Claim 4.
- `SGCrit/Special.lean`: special edges, `c_e` and `Z_e`, and (P1) and (P3) in the form used by Lemma 3.1. Here
  `c_e + 1` is defined as `min (X Δ V)`. This equals `min Q_e`, which follows from the remark after the
  definition of `c_e` in Section 2 of the note: `min Q_e = min(a, b)` with `a = min(X \ V)` and `b = min(Y \ W)`,
  and `V \ X = Y \ W`. The components of `C_n[V ∪ W]` are not formalised in this part.
- `SGCrit/Colouring.lean`: the colouring `f` of Section 3, with "blocked" and "largest element that is not
  blocked" as in the note, and the proof of Theorem 1.1 from Lemma 3.1.
- `SGCrit/Key.lean`: Lemma 3.1 through Claims 1–4. The counts to the right of `c_1` in Claims 1 and 2 use `|Z| = k`
  and the agreement of `Z` with `V` or `W` before `c_1`, so (P2) is not needed. Claim 4 is proved for every element
  of `D`.
- `SGCrit/Main.lean`: the rotation that puts `1` into `V`, and the final statements.

Theorem 1.2 and Lemma 5.1 (version 2 of this record):

- `SGCrit/Lemma51.lean`: Lemma 5.1, with the colouring of its proof, and the basic colouring for an edge `VW` that
  is the only special edge (`basic_colouring`). The note cites [ST20, Proposition 21] for the edges with this
  property that occur in the proofs of Theorems 1.2 and 1.3 (one run of `D`, and two runs whose components have odd
  size); here the basic colouring is checked directly instead, so that proposition is not used.
- `SGCrit/Arc.lean`: rotations of `C_n` (they preserve interlacing and pull colourings back); the alternation of
  `V` and `W` across an element of `D` whose two neighbours lie in `V ∪ W` (from interlacing); and the arcs of
  positions in `V ∪ W`, which play the role of the components of `C_n[V ∪ W]`. Every special edge agrees with `V`
  or with `W` on each arc. Flipping a single arc of odd length never gives a `k`-set (`σ(P) ≠ 0`), and flipping an
  arc of even length whose two neighbours lie in `D` gives a special edge (`σ(P) = 0`, by an involution that pairs
  consecutive positions).
- `SGCrit/Five.lean`: the proof of Theorem 1.2. A rotation puts an element of `D` whose predecessor is not in `D`
  at `1`, so that `D = {1, a, b}` in the note's numbering (in Lean `D = {0, a, b}`, with `a` and `b` one smaller),
  and the arcs between consecutive elements of `D` are the components. Each end of a special edge agrees with `V`
  on all components, on none, on all but exactly one, or on exactly one (`Norm5.classify`), and the roles of the
  components (empty, odd, flipped) then leave at most one special edge other than `{V, W}`. The cases are those of
  the note: one run of `D` (basic colouring), two runs (basic colouring if both components have odd size,
  otherwise Lemma 5.1 with `c` the run of one element), and three runs of one element. In the last case the note
  uses the regularity of `V` and `W`; the Lean proof splits by the sizes of the three components instead. If all
  three are even, `V` is regular and Theorem 1.1 applies. Otherwise exactly one component has even size, flipping
  it gives the only special edge other than `{V, W}`, and Lemma 5.1 applies with `c` an element of `D` next to that
  component. (When neither `V` nor `W` is regular, the two odd components are the note's `{w}` and `{v}`.)

Theorem 1.3 and Lemmas 6.1 and 6.2 (new in version 3):

- `SGCrit/Lemma61.lean`: Lemma 6.1 with at most two colours: the colouring of the note's proof, with the existence
  of a colour outside `B(U)` by the Lemma 5.1 argument when `|T| = 1` and by the counting hypothesis when
  `T = {c, c'}`.
- `SGCrit/Lemma62.lean`: Lemma 6.2: the vertices `S*` and `U_a`, the colouring of the note's proof, and its
  properness, with the note's arguments.
- `SGCrit/Arc6.lean`, `SGCrit/Six.lean`, `SGCrit/SixTools.lean`: after a rotation, `D = {0, a, b, c}` with `n − 1 ∉ D`
  (in the note's numbering `{1, a+1, b+1, c+1}`). A special edge is written as `flip g₀ g₁ g₂ g₃`, which agrees with
  `V` on the arcs `j` with `gⱼ = true` and with `W` on the others (the note's `X_F` for the set `F` of the other
  arcs). Every end of a special edge has this form, `|flip g| = k` holds exactly when the values `σ` of the flipped
  arcs add up to `0`, and then `{flip g, flip ¬g}` is a special edge. The size of `flip g ∩ flip h` is the sum over
  the arcs on which they agree (the note's agreement of `X_F` and `X_G`). On an arc of odd length, the end containing
  its first position has one more element (`σ = ±1`), and the separator fact follows from interlacing.
- `SGCrit/SixA.lean` … `SGCrit/SixE.lean`: the cases of the note. Further rotations and the exchange of `V` and `W`
  bring each configuration to a standard position. Runs `(4)`: basic colouring. Runs `(3,1)`: basic colouring if
  both components are odd, otherwise Lemma 5.1. Runs `(2,2)`: basic colouring if both components are odd,
  otherwise Lemma 6.2. Runs `(2,1,1)`: Lemma 5.1 if exactly one component is even, Lemma 6.1 with three special
  edges if all three are even. Runs `(1,1,1,1)`: the note uses the regularity of `V` and `W`; the Lean proof splits
  by the parities of the four components instead. If all four are even, `V` is regular and Theorem 1.1 applies. If
  all four are odd, the values of `σ` alternate and Lemma 6.1 applies with the note's two choices of colours (after
  exchanging `V` and `W` if needed). If exactly two are odd and no single position of `V` forms a component, `W` is
  regular (the note's gap argument, `regular_of`) and Theorem 1.1 applies with `V` and `W` exchanged. Otherwise a
  rotation puts such a component `{v}` first; if the other odd component is a single position `{w}`, these are the
  note's `{v}` and `{w}`, and Lemma 6.1 applies with the three special edges obtained by flipping the even
  components `Q`, `Q'` and both, as in the note; if not, `V` is regular and Theorem 1.1 applies.

Not formalised: Remark 4.1 (at the end of Section 4); Lemma 6.1 with more than two colours, and Lemma 6.2 in general
position (it is formalised after a rotation), neither of which is needed for Theorem 1.3; the remark after the proof
of Theorem 1.3 (the case `k = 2`, by [ST20, Theorem 26]); [ST20, Theorem 20] (the named input `premise_ST20`); and
the computations reported in the abstract and in Section 7 (the `SG(18,6)` and `SG(12,4)` examples, the checks for
`n ≤ 27`, and the SAT runs). None of these is used in the proofs of the colouring parts.

## Building

Lean `v4.35.0` (`lean/lean-toolchain`) and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`.
The recorded build did not use `lake`: it compiled each file directly with `lean`, in the dependency order of
`lean/BUILD_ORDER.txt`, against a prebuilt Mathlib at that commit, with no errors and no warnings (compiler
output in `build_final/`). `lean/lakefile.toml` is provided for convenience (`lake exe cache get && lake build`).
The waves (groups of files compiled in parallel, each file importing only files of earlier waves) were:

```
SGCrit/Spec, SGCrit/Basic + SGCrit/Spec2, SGCrit/Structure + SGCrit/Spec3, SGCrit/Count, SGCrit/Key, SGCrit/Special,
SGCrit/Colouring + SGCrit/Example, SGCrit/Main, SGCrit/Lemma51, SGCrit/Arc + SGCrit/Lemma61, SGCrit/Five,
SGCrit/Arc6, SGCrit/Six + SGCrit/Lemma62, SGCrit/SixTools, SGCrit/SixA, SGCrit/SixB, SGCrit/SixC, SGCrit/SixD,
SGCrit/SixE, SGCrit, AxiomsCheck/SGCritAxioms
```

## Review

The statements and proofs of version 1 were reviewed by an independent auditor that did not write the code
(`audits/AUDIT_1.md`, with the response `audits/AUDIT_1_RESPONSE.md`). The new modules of version 2 were reviewed
in the same way (`audits/AUDIT_2.md`, with the response `audits/AUDIT_2_RESPONSE.md`), and so were those of version 3
(`audits/AUDIT_3.md`, with the response `audits/AUDIT_3_RESPONSE.md`).

## Acknowledgement

Generative AI tools were used to write code, run analyses and draft text; the author directed the work and takes
full responsibility for its content. The audit reports in `audits/` are independent readings of the Lean sources
against the note by AI agents that did not write the code.
