# SGCrit — Lean 4 check of "Critical edges of Schrijver graphs"

A Lean 4 / Mathlib formalization of Theorems 1.1, 1.2 and 1.3 of the note below, with their proofs through Lemmas 3.1,
5.1, 6.1 and 6.2, of Lemmas 6.1 and 6.2 in the generality of the note, of the contraction lemma (Lemma 7.1) and its
level form (Corollary 7.3), of the first sentence of Theorem 1.4 (for `d = 5, 6, 7` and `k > ⌊d/2⌋`, an edge of
`SG(2k+d,k)` is critical if and only if it is interlacing) and of its second sentence for `d = 5` (the interlacing edge
of `SG(9,2)` joining `{1,5}` and `{3,7}` is not critical); of Theorem 1.5 (`QG(n,k) = XG(n,k)`, Section 9), with Lemma 9.8
(the recursion of Kaiser and Stehlík) and two results of Kaiser and Stehlík as named inputs (the definitions of Kaiser
and Stehlík for the graphs `XG(n,k)` are formalized as written in their paper and identified with those of the note);
and a check of Example 2.2
and of the example in `SG(12,4)` of Section 10. The finite case checks of Theorem 1.4 (colourings, vertex lists, the coverage of all
interlacing edges, and for its second sentence a refutation of a SAT instance, checked by a checker proved sound in
Lean) are checked by the Lean kernel. The two
results from the literature that these proofs use, the lower bound of Lovász and Schrijver and Theorem 20 of Simonyi
and Tardos, are derived here from a single named input: an equivalent form of the Borsuk–Ulam theorem for Borsuk
graphs (Lovász 1983; Proposition 13 of Simonyi and Tardos), following their Section 4.1. (The note also cites
Proposition 21 of Simonyi and Tardos, which the Lean proofs replace by a direct check of the basic colouring.)

> Tejasvi Singh Tomar, *Critical edges of Schrijver graphs* (2026), version 5. https://doi.org/10.5281/zenodo.25583341

Theorem, lemma and example numbers refer to that version of the note (versions 1–3 were titled *Edges at regular
vertices of Schrijver graphs are critical*; their results keep their numbers in versions 4 and 5; version 5 adds
Section 9, on the projective quadrangulations of Kaiser and Stehlík, and its remarks section, Section 9 in version 4, is
Section 10). The Lean statements were compared with the version whose `main.tex` has sha256
`a7ffcfcd74b004f6529e631172a5dd7f30e7e65cd4e495f94bbb8e80914e2187`.

Version 7 of this record accompanies version 5 of the note, as version 6 does. It adds the definitions of Kaiser and
Stehlík [KS2] for the graphs `XG(n,k)`, as written in their paper, and the proof that they give the almost-interlacing
pairs of Section 9 of the note; Theorem 1.5 is now also stated with the named input [KS2, Theorem 1.1] about the graph
of [KS2] itself (see "The definitions of [KS2]" below). The Lean files of version 6 are unchanged in version 7, except
the root module `SGCrit.lean`, the axiom check and the documentation strings of `SGCrit/SpecF.lean` and
`SGCrit/QGXG/Thm15.lean`. Version 6 added Theorem 1.5 of Section 9 (see "Theorem 1.5" below) and the second sentence of
Theorem 1.4 for `d = 5` (see "Theorem 1.4, second sentence, for `d = 5`" below); the Lean files of version 5 are
unchanged in version 6, except the root module `SGCrit.lean`, the axiom check and the documentation string of
`SGCrit/SpecD.lean` (which points to the new statements). Version 5
added Section 7 and the first sentence of Theorem 1.4 of version 4 of the note (see "The contraction lemma and
Theorem 1.4" below). Version 4 derived the two named inputs of versions 1–3 from the Borsuk
graph bound and added Lemma 6.1 as stated in the note (for any number of colours), Lemma 6.2 in general position and
the example in `SG(12,4)`; version 3 added Section 6 of the note (Theorem 1.3 and Lemmas 6.1 and 6.2), and version 2
Section 5 (Theorem 1.2 and Lemma 5.1). The Lean files of version 4 are unchanged in version 5, except the root module
`SGCrit.lean`, the axiom check, and the documentation strings of `SGCrit/Spec4.lean`, `SGCrit/Spec5.lean` and
`SGCrit/Example124.lean` (which now refer to version 4 of the note).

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

The statements above take two named inputs. `premise_LS n k` is the lower bound of Lovász (1978) for Kneser graphs,
shown by Schrijver (1978) to hold for `SG(n,k)`; its proof is topological and is not part of Mathlib.
`premise_ST20 n k` is Theorem 20 of Simonyi and Tardos (*On 4-chromatic Schrijver graphs: their structure,
non-3-colorability, and critical edges*, Acta Math. Hungar. 161 (2020); results are numbered as in
arXiv:1912.03724v1, as in the note) for `SG(n,k)`: an edge of `SG(n,k)` that is not interlacing is not critical;
it is used only for the "only if" directions of Theorems 1.2 and 1.3. The colouring parts have no named input. Both
named inputs are proved below from the Borsuk graph bound, which is then the only named input of Theorems 1.1–1.3.

### The named inputs from the Borsuk graph bound (version 4)

The statements are in `SGCrit/Spec4.lean`.

- **The named input of version 4**: `SGCrit.BorsukGraphBound`. For `d ≥ 0` and `ε > 0`, the Borsuk graph `B(d, ε)`
  has as vertices the points of the unit sphere `S^d` of `ℝ^{d+1}`, two distinct points `x, y` being adjacent when
  `‖x + y‖ < ε` (`SGCrit.borsukGraph`; the Borsuk graphs are due to Erdős and Hajnal). Definition 7 of Simonyi and
  Tardos has no distinctness condition; this changes nothing for `ε ≤ 2` and only removes the loops that the literal
  definition has for `ε > 2`. The named input says that `B(d, ε)` has no proper colouring with `d + 1` colours. This
  is Proposition 13 of Simonyi and Tardos, an equivalent form of the Borsuk–Ulam theorem (L. Lovász, *Self-dual
  polytopes and the chromatic number of distance graphs on the sphere*, Acta Sci. Math. (Szeged) 45 (1983),
  317–323). It is not proved here.
- **[ST20, Lemma 18]** (the strong form of Gale's lemma that the proof of Lemma 3.5.1 in Matoušek's book shows), with
  no named input: `SGCrit.gale_stmt : SGCrit.stmt_gale`. For `k ≥ 1` there are points `x_0, …, x_{d+2k−1}` of `S^d`
  such that for every `x ∈ S^d` some interlacing edge `VW` of `SG(d+2k, k)` has `⟪x, x_i⟫ > 0` for all `i ∈ V` and
  `⟪−x, x_j⟫ > 0` for all `j ∈ W`. This holds for every `d ≥ 0` (Lemma 18 is stated for `d > 0`; the case `d = 0`
  is used by Proposition 19 when `n = 2k`).
- **Schrijver's theorem**: `SGCrit.schrijver_BU : SGCrit.stmt_schrijver`. The Borsuk graph bound implies
  `SchrijverBound`, that is, `premise_LS n k` for all `n ≥ 2k ≥ 2` ([ST20, Proposition 17]; obtained here from the
  homomorphism of Proposition 19, since the graph of Proposition 19 is a subgraph of `SG(n,k)`).
- **[ST20, Theorem 20]**: `SGCrit.ST20_strong_BU : SGCrit.stmt_ST20_strong`,
  `SGCrit.ST20_chromatic_BU : SGCrit.stmt_ST20_chromatic` and `SGCrit.ST20_BU : SGCrit.stmt_ST20`. Under the Borsuk
  graph bound, for `n ≥ 2k ≥ 2` and every vertex `V₀` of `SG(n,k)`, deleting all non-interlacing edges at `V₀`
  leaves a graph with no proper colouring with `n − 2k + 1` colours ([ST20, Proposition 19]), so its chromatic number
  is still `n − 2k + 2`; and `premise_ST20 n k` holds for all `n` and `k`.
- **Theorems 1.1, 1.2 and 1.3 with the Borsuk graph bound as their only named input**:
  `SGCrit.critical_BU : SGCrit.stmt_critical_BU`, `SGCrit.thm12_BU : SGCrit.stmt_thm12_BU` and
  `SGCrit.thm13_BU : SGCrit.stmt_thm13_BU`.

### Lemmas 6.1 and 6.2 in general, and the example in `SG(12,4)` (version 4)

The statements are in `SGCrit/Spec5.lean`. Combined with `schrijver_BU` (an edge of `SG(n,k)` forces `n ≥ 2k ≥ 2`),
the criticality forms of the two lemmas also follow from the Borsuk graph bound alone; this combination is not stated
as a separate declaration. For the example it is `example124_critical`.

- **Lemma 6.1 as stated in the note**, for any number of colours: `SGCrit.lemma61_gen : SGCrit.stmt_lemma61_gen`
  (colouring part, with no named input) and `SGCrit.lemma61_gen_critical : SGCrit.stmt_lemma61_gen_critical`
  (criticality, under `premise_LS n k`). The hypotheses are `SGCrit.Lemma61Hyp`: the special edges
  `e_i = {Z_i, Y_i}` other than `{V, W}` receive colours `c_i ∉ V ∪ W` with `c_i − 1, c_i + 1 ∈ Y_i`, and for every
  set `T` of at least two distinct colours and every choice of indices `i(c)` with `c_{i(c)} = c` (`c ∈ T`), the set
  `(⋂_{c ∈ T} Y_{i(c)}) ∖ N(T)` has fewer than `k − |T|` elements, where `N(T) = {c − 1, c + 1 : c ∈ T}`. As in
  `stmt_lemma61`, the `e_i` are listed as distinct special edges (`Z_i = Z_j` or `Z_i = Y_j` forces `i = j`) such
  that every special edge is `{V, W}` or some `e_i`; the `e_i` may include `{V, W}`, which slightly generalises the
  lemma.
- **Lemma 6.2 in general position**: `SGCrit.lemma62_general : SGCrit.stmt_lemma62_general` (colouring part, with
  no named input) and `SGCrit.lemma62_general_critical : SGCrit.stmt_lemma62_general_critical` (criticality, under
  `premise_LS (2k+4) k`): if `VW` is an interlacing edge of `SG(2k+4,k)`, `D = {a, a+1, b, b+1}` with
  `fwd (a+1) b ≥ 2` (with the bound on the component ending at `a − 1`, this says that `{a, a+1}` and `{b, b+1}` are
  two separate runs; it excludes `b = a + 2`), both components of `C_n[V ∪ W]` have even size, and the component
  ending at `a − 1` has at least four
  elements, then `SG(2k+4,k) − VW` has a proper colouring with `5` colours, and `VW` is critical. The sizes of the
  components are written with `fwd`: the component from `a + 2` to `b − 1` has `fwd (a+1) b − 1` elements, and the
  one from `b + 2` to `a − 1` has `fwd (b+1) a − 1`.
- **The example in `SG(12,4)` of Section 10**: `SGCrit.example124 : SGCrit.stmt_example124`, with no named input,
  and `SGCrit.example124_critical : SGCrit.stmt_example124_critical`, under the Borsuk graph bound. For
  `V = {1,3,7,9}` and `W = {2,4,8,10}`: `VW` is interlacing, neither end is regular, and `D = {5,6,11,12}`; the only
  special edge other than `{V, W}` is `{X, Y}` with `X = {1,3,8,10}` and `Y = {2,4,7,9}`; for each end `Z` and each
  `c ∈ D` some vertex `U` disjoint from `Z` has `U ∩ D = {c}` (the proof uses the eight vertices listed in the
  note); and `SG(12,4) − VW` has a proper colouring with `5` colours, by Lemma 6.2 with `a = 5`, so that `VW` is
  critical. The conclusion that the note draws from these vertices is not formalised.

### The contraction lemma and Theorem 1.4 (version 5)

The statements are in `SGCrit/SpecC.lean` (Lemma 7.1) and `SGCrit/SpecD.lean` (Corollary 7.3 and Theorem 1.4).

- **Lemma 7.1 (contraction lemma)**: `SGCrit.lemmaC : SGCrit.stmt_lemmaC`, with no named input. Let `k ≥ 2`,
  `n ≥ 2k + 1`, and let `VW` be an edge of `SG(n,k)` with `x, x + 2 ∈ V` and `x + 1 ∈ W`. With `C_{n-2}` the cycle
  `C_n` without `x, x + 1` (relabelled by `i ↦ x + 2 + i`), `V' = V ∖ {x}` and `W' = W ∖ {x + 1}`: `V'W'` is an edge
  of `SG(n-2,k-1)`, there is a homomorphism `φ : SG(n,k) → SG(n-2,k-1)` with `φ(A) ⊆ A` under which `VW` is the only
  edge mapped onto `V'W'`, and every proper colouring of `SG(n-2,k-1) − V'W'` gives one of `SG(n,k) − VW` with the
  same number of colours. `SGCrit.lemmaC_critical` (under `premise_LS n k`) and `SGCrit.lemmaC_BU` (under the Borsuk
  graph bound) give the criticality statement of the lemma.
- **Corollary 7.3 (level form)**, colouring form for edges, with no named input: `SGCrit.cor73 : SGCrit.stmt_cor73`.
  For `d ≥ 1` and `K ≥ 2`: if `SG(2K+d,K) − VW` has a proper colouring with `d + 1` colours for every interlacing edge
  `VW`, and so has `SG(2k+d,k) − VW` for every `k > K` and every interlacing edge `VW` all of whose components (of
  `C_n[V ∪ W]`) have at most two elements, then so has `SG(2k+d,k) − VW` for every `k ≥ K` and every interlacing edge.
  (The note states it for shapes; an edge is critical exactly when such a colouring exists, by the lower bound of
  Lovász and Schrijver.) Corollary 7.2 is used inside its proof (contracting a component with at least three
  elements keeps the edge interlacing, `SGCrit.interlacing_pre`).
- **Theorem 1.4, first sentence, colouring part (with no named input)**: `SGCrit.thm14_colouring_567`, that is
  `SGCrit.stmt_thm14_colouring d` for `d = 5, 6, 7` (`thm14_colouring_5`, `_6`, `_7`). For every `k > ⌊d/2⌋` and
  every interlacing edge `VW` of `SG(2k+d,k)`, the graph `SG(2k+d,k) − VW` has a proper colouring with `d + 1`
  colours.
- **Theorem 1.4, first sentence**: `SGCrit.thm14_BU_567`, that is `SGCrit.stmt_thm14_BU d` for `d = 5, 6, 7`, with
  the Borsuk graph bound as the only named input: for every `k > ⌊d/2⌋`, an edge of `SG(2k+d,k)` is critical if and
  only if it is interlacing. The "only if" direction is [ST20, Theorem 20] (`SGCrit.ST20_BU`), as in the note.

The finite checks of Theorem 1.4 follow Corollary 7.3 with `K = ⌊d/2⌋ + 1` (`K = 3` for `d = 5`, `K = 4` for
`d = 6, 7`), but are organised differently from Section 8 of the note. At the level `k = K` the Lean proof checks a
colouring for every interlacing edge with `0 ∈ V` (`d = 5`: 252 edges) or for one edge in each rotation class of
these edges (`d = 6`: 217 classes; `d = 7`: 429), instead of colouring a few shapes and covering the others by
Corollary 7.2 from lower levels. For `K < k < d` it checks the interlacing edges all of whose components have at most
two elements in the same way (`d = 5`, `k = 4`: 24 edges; `d = 6`, `k = 5`: 35 edges; `d = 7`, `k = 5, 6`: 23 and 4
rotation classes; for `d = 5`, `k = 5` these edges have a regular end). At `k = d` such edges have a regular end
(`SGCrit.isRegular_of_noThree_eq`), so Theorem 1.1 applies, and for `k > d` there are none. Each certificate is a
list of colours of all vertices (in the order of a generator of the vertices whose completeness is proved,
`SGCrit.vertsComplete_cycSets`) with an anchor position for each colour: two vertices of the same colour that contain
its anchor intersect, and every other pair of vertices of the same colour is checked. The kernel checks every
certificate (`decide +kernel`, which adds no axiom), and checks that every interlacing edge with `0 ∈ V` (with the
condition on the components where it applies) is covered, up to rotation. The colourings for `d = 7` and five for
`d = 6` were obtained from the colourings in the ancillary files of the note by rotations and reflections of the
cycle, one for `d = 6` by the map of Lemma 7.1, and the others by a search written for this record; the kernel checks
all of them.

`#print axioms` for `colouring`, `critical`, `critical_of_SchrijverBound`, `Edge.key` (Lemma 3.1),
`Edge.colour_proper`, `Example.example_2_2`, `colouring5`, `thm12`, `lemma51`, `lemma51_critical`,
`basic_colouring`, `Norm5.colorable`, `colouring6`, `thm13`, `lemma61`, `lemma62`, `Norm6.colorable`, `gale_stmt`,
`schrijver_BU`, `ST20_strong_BU`, `ST20_chromatic_BU`, `ST20_BU`, `critical_BU`, `thm12_BU`, `thm13_BU`,
`lemma61_gen`, `lemma61_gen_critical`, `lemma62_general`, `lemma62_general_critical`, `example124`,
`example124_critical`, `lemmaC`, `lemmaC_critical`, `lemmaC_BU`, `cor73`, `thm14_BU_of_colouring`, `d5_colouring`,
`d5_critical_iff`, `d6_colouring`, `d7_colouring`, `thm14_colouring_5`, `_6`, `_7`, `thm14_BU_5`, `_6`, `_7`,
`thm14_colouring_567`, `thm14_BU_567`, `RUP.unsat_of_run`, `D5W.cnf_unsat`, `D5W.not_critical_of_unsat`, `d5_edge`,
`thm14_second_5`, and `QGXG.parity`, `QGXG.profile`, `QGXG.L1`, `QGXG.L2`, `QGXG.L3`, `QGXG.cor_L3`, `QGXG.L4`,
`QGXG.disj`, `QGXG.qg_sub_xg`, `QGXG.qg_le_xg`, `QGXG.thm15`, `QGXG.qg_adj_iff`, `QGXG.xg_colorable` and
`QGXG.qg_critical` reports `[propext, Classical.choice, Quot.sound]` (`AxiomsCheck/SGCritAxioms.lean`).

### Theorem 1.4, second sentence, for `d = 5` (version 6)

The statements are in `SGCrit/SpecE.lean`.

- **Theorem 1.4, second sentence, for `d = 5`** (with no named input): `SGCrit.thm14_second_5 :
  SGCrit.stmt_thm14_second 5`, that is, for `k = ⌊5/2⌋ = 2` some interlacing edge of `SG(9,2)` is not critical; and
  `SGCrit.d5_edge : SGCrit.stmt_d5_edge`: the vertices `{0,4}` and `{2,6}` of `SG(9,2)` (the note's `{1,5}` and
  `{3,7}`) form an interlacing edge, and this edge is not critical. The note takes this case from [ST20, Theorem 26].
  `stmt_thm14_second d` is stated for every `d`; only `d = 5` is proved.

The proof uses no named input, in particular no lower bound on `χ(SG(9,2))`. The clause list `SGCrit.D5W.cnf`
(`SGCrit/D5WGen.lean`, generated in Lean from the 27 vertices of `SG(9,2)`) says that `SG(9,2) − VW` has a proper
colouring with `6` colours in which `V` and `W` get colour `0` and the vertices `{1,3}`, `{2,5}`, `{6,8}`, which form a
clique with `V` in `SG(9,2) − VW`, get the colours `1`, `2`, `3`. A refutation of it in the LRAT format
(`SGCrit/D5WSteps.lean`, data: 144 added clauses, the last one empty) is checked in the kernel (`SGCrit/D5WCheck.lean`,
`decide +kernel`, about half a minute and 4 GB of memory) by a checker for reverse unit propagation with hints that is
proved sound in Lean (`SGCrit/Rup.lean`; `SGCrit.RUP.unsat_of_run`: if the check succeeds, no assignment satisfies all
clauses). `SGCrit/D5WSem.lean` turns colourings into assignments: after a renaming of the colours that fixes the
clique, a proper colouring of `SG(9,2) − VW` with `6` colours in which `V` and `W` have the same colour would satisfy
the clause list. So every proper colouring of `SG(9,2) − VW` with at most `6` colours gives `V` and `W` different
colours and is a proper colouring of `SG(9,2)`; since `SG(9,2)` has a proper colouring with `7` colours (the colouring
`U ↦ min(min U, n − 2k + 1)`), the two graphs have proper colourings with the same numbers of colours, and
`χ(SG(9,2)) ≤ χ(SG(9,2) − VW)`. (For `d = 6, 7` the note justifies its symmetry breaking by
`χ(SG(2k+d,k)) = d + 2`; this argument does not need that.) The clause list is the same, clause by clause and in the
same order, as the instance `d5_k2_V1-5_W3-7.cnf` in the ancillary files of the note, from which the refutation was
produced with the SAT solver CaDiCaL; the Lean statements do not depend on either file.

### Theorem 1.5: `QG(n,k) = XG(n,k)` (version 6)

Section 9 of the note proves that the graphs `QG(n,k)` of Kaiser and Stehlík [KS17] equal the graphs `XG(n,k)` of
almost-interlacing pairs [KS2]. The Lean files are in `SGCrit/QGXG/` and `SGCrit/SpecF.lean`; as in Section 9 of the
note, they number the cycle `C_n` by `[n] = {1, …, n}`.

- **Definitions** (`SGCrit/QGXG/Basic.lean`): vertices and pairs, gaps, control systems (C1)–(C4), switching,
  alternators and almost-interlacing pairs (`SGCrit.QGXG.AlmostInter`). `XG(n,k)` (`SGCrit.QGXG.XG`, in
  `SGCrit/SpecF.lean`) joins two vertices that form an almost-interlacing pair.
- **Lemmas 9.1–9.7**, with no named input: Lemma 9.1 (`parity`), Lemma 9.2 (`profile`), Lemma 9.3 (`L1`), Lemma 9.4
  (`L2`), Lemma 9.5 (`L3`), Corollary 9.6 (`cor_L3`) and Lemma 9.7 (`L4`), in the namespace `SGCrit.QGXG`.
- **The named input** `SGCrit.QGXG.KSRec`: Lemma 9.8, the recursion of Kaiser and Stehlík for the labels of the edges
  of `QK(n,k)` (the family `EK`) and of the ball `QB^black(n,k)` (the family `EB`), which the note reads off the
  construction of [KS17]. It is stated as the inclusions that the proof uses, with `V_0(m,k) = V(m − 1,k)`
  [KS17, Lemma 3] and without the non-singularity condition of `E_3` (which the note remarks is not needed).
- **Lemma 9.9** (`disj`) and **the induction** of the proof of Theorem 1.5 (`qg_sub_xg`, `qg_le_xg`): under the
  recursion, every pair in `EK(n,k)` is almost-interlacing, so every edge of `QG(n,k)` (`SGCrit.QGXG.QG`, the graph
  with edge family `EK`) is an edge of `XG(n,k)`.
- **Theorem 1.5**: `SGCrit.QGXG.thm15 : SGCrit.QGXG.stmt_thm15`. Under the recursion, and with the named inputs
  `χ(QG(n,k)) ≥ n − 2k + 2` ([KS17, Theorem 1]) and "every edge of `XG(n,k)` is critical" ([KS2, Theorem 1.1]),
  `QG(n,k) = XG(n,k)`. The bound `χ(XG(n,k)) ≤ n − 2k + 2` is proved (`xg_colorable`). Hence two vertices are adjacent
  in `QG(n,k)` exactly when they form an almost-interlacing pair (`qg_adj_iff`), and every edge of `QG(n,k)` is
  critical (`qg_critical`).

The closure lemmas are proved with an invariant instead of the note's gap-by-gap parity checks
(`SGCrit.QGXG.altOK_iff_const`): for a list of control pairs `(c_i, d_i)` and disjoint `A`, `B` with `|A ∪ B|` even,
switching gives an interlacing pair exactly when `[z ∈ A] + |{i : d_i ≤ z}| + |{i : z ≤ c_i}| + |{s ∈ A ∪ B : s ≤ z}|`
has the same parity for all `z ∈ A ∪ B`; each closure lemma compares this quantity at a few points before and after
the change. `XG n k` is defined from Section 9 of the note, which identifies its alternators with those of [KS2,
Section 3], and so its almost-interlacing pairs with those of [KS2]; version 7 formalizes this identification (next
section). The statement that `XG(n,k)` is a quadrangulation of `RP^{n−2k}` is not formalized.

### The definitions of [KS2] (version 7)

The statements are in `SGCrit/SpecG.lean`, the definitions in `SGCrit/QGXG/KS2.lean` (namespace `SGCrit.QGXG.KS2`;
[KS2] is cited with the numbering and definitions of arXiv:2007.09204v1, Sections 2 and 3).

- **Definitions of [KS2], as written there**: the interval `[a, b]` of `C_n` (`cIcc`), `AB`-admissible intervals
  (`Admissible`: `|[d,c] ∩ A| = |[d,c] ∩ B| = c` and `c, d ∉ A ∪ B`), switching at `[d, c]` by symmetric differences
  (`switch`) and along a sequence of intervals, in order (`switchAlong`), interlacing pairs (`Interlacing`: `A` and `B`
  alternate on `[n]`, read from `1` to `n`), and almost-interlacing pairs (`AlmostInter`: lists
  `1 ≤ c_1 < ⋯ < c_m ≤ k − 1` and `k + 1 ≤ d_m < ⋯ < d_1 ≤ n` such that every `[d_i, c_i]` is `AB`-admissible and
  switching along `([d_i, c_i])_{i ∈ [m]}` gives an interlacing pair). `SGCrit.QGXG.XGks` is the graph `XG(n,k)` of
  [KS2].
- **The identification**, with no named input: `SGCrit.QGXG.KS2.almostInter_iff` (a pair is almost-interlacing in the
  sense of [KS2] if and only if it is in the sense of Section 9 of the note) and `SGCrit.QGXG.xg_eq :
  SGCrit.QGXG.stmt_xg_eq` (`XGks n k = XG n k`). The only step that is not a matter of form is that alternation read
  from `1` to `n` implies cyclic alternation, because `|A ∪ B| = 2k` is even (`SGCrit.QGXG.const_of_lin`).
- **Theorem 1.5 with the input from [KS2] stated in its definitions**: `SGCrit.QGXG.thm15_ks2 :
  SGCrit.QGXG.stmt_thm15_ks2`. Under the recursion (`KSRec`), if `χ(QG(n,k)) ≥ n − 2k + 2` ([KS17, Theorem 1]) and
  every edge of the graph `XG(n,k)` of [KS2] is critical ([KS2, Theorem 1.1]), then `QG(n,k)` is that graph; under the
  same hypotheses, two vertices are adjacent in `QG(n,k)` exactly when they form an almost-interlacing pair in the
  sense of [KS2] (`qg_adj_iff_ks2`), and every edge of `QG(n,k)` is critical (`qg_critical_ks2`). `KSRec` and the
  input from [KS17] are stated, as before, through the note's reading of the construction of [KS17].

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

The named inputs from the Borsuk graph bound (new in version 4), following [ST20, Section 4.1]:

- `SGCrit/Gale.lean`, with `SGCrit/GaleSign.lean` and `SGCrit/GaleComb.lean`: [ST20, Lemma 18] for the points
  `x_i = (−1)^i γ(i)/‖γ(i)‖` (`i = 0, …, d + 2k − 1`) on the moment curve `γ(t) = (1, t, …, t^d)`: points on the
  moment curve with alternating signs, as in the proof of Gale's lemma that Simonyi and Tardos cite (J. Matoušek,
  *Using the Borsuk–Ulam theorem*, Universitext, Springer, 2003, Lemma 3.5.1, where the proof is attributed to an
  observation of Ziegler). For `x ≠ 0`, `p(t) = ⟪x, γ(t)⟫` is a nonzero polynomial of degree
  at most `d`, and `⟪x, x_i⟫` has the sign of `(−1)^i p(i)`. Away from its roots, `p` has the sign of a constant
  times `(−1)^{N(t)}`, where `N(t)` is the number of roots greater than `t`, counted with multiplicity. Call a
  position `i` with `p(i) ≠ 0` a break if the previous such position has the same sign of `(−1)^i p(i)`. The
  quantity `N(i) + Z(i)`, with `Z(i)` the number of positions below `i` where `p` vanishes, never increases along
  the positions where `p` does not vanish, drops at every break, and lies between the number `z` of positions where
  `p` vanishes and the number `R ≤ d` of roots. So there are at most `R − z` breaks, and at least
  `(d + 2k − z) − (R − z) ≥ 2k` positions remain whose signs alternate. Their first `2k` give the interlacing edge:
  `V` consists of the positions with `⟪x, x_i⟫ > 0`, `W` of the others.
- `SGCrit/BorsukHom.lean`: by compactness of `S^d`, Gale's lemma holds with a uniform margin `η > 0`
  (`SGCrit.uniform_gale`). The map of [ST20, Proposition 19] (`SGCrit.exists_hom`) sends `x ∈ S^d` to a vertex `V`
  with `⟪x, x_i⟫ > η/2` for all `i ∈ V`, preferring
  vertices other than `V₀` that are not non-interlacing neighbours of `V₀`, then vertices other than `V₀`, then
  `V₀`. It is a homomorphism from `B(d, η/2)` to `SG(d+2k, k)` with the non-interlacing edges at `V₀` deleted. Since
  this graph is a subgraph of `SG(d+2k, k)`, the same map gives [ST20, Proposition 17].
- `SGCrit/FromBU.lean`: the named inputs and Theorems 1.1–1.3. For `premise_ST20` and `stmt_ST20_chromatic` it also
  uses the colouring
  `U ↦ min(min U, n − 2k + 1)` of `SG(n,k)` with `n − 2k + 2` colours, so that deleting a non-interlacing edge
  keeps the chromatic number at `n − 2k + 2`.

Lemmas 6.1 and 6.2 in general, and the example (new in version 4):

- `SGCrit/Lemma61Gen.lean`: the colouring of `SGCrit/Lemma61.lean`; only the existence of a colour that is not
  blocked is proved anew. If every element of `T = U ∩ D` is blocked, choose for each `c ∈ T` an index `i(c)` with
  `c_{i(c)} = c` and `U` disjoint from `Z_{i(c)}`. If `|T| = 1` the argument of Lemma 5.1 applies; if `|T| ≥ 2`, the
  `k − |T|` elements of `U ∖ T` lie in `(⋂_{c ∈ T} Y_{i(c)}) ∖ N(T)`, contrary to the hypothesis.
- `SGCrit/Lemma62Gen.lean`: the rotation by `n − a` moves `{a, a+1}` to `{0, 1}`; it preserves interlacing and the
  distances `fwd`, and colourings pull back along it, so the rotated form `lemma62` applies. (Not to be confused with
  `SGCrit.lemma62_gen` of `SGCrit/Lemma62.lean`, the rotated form with `n = 2k + 4` as a hypothesis.)
- `SGCrit/Example124.lean`: the finite facts by kernel computation (`decide +kernel`), with the vertices `U` listed
  in the note; for the special edges, an end determines the other one, so it suffices to check the `70` subsets of
  size `4` of `V ∪ W`.

Not formalised: Remark 4.1 (at the end of Section 4); the remark after the proof
of Theorem 1.3 (the case `k = 2`, by [ST20, Theorem 26]); [ST20, Proposition 13], the Borsuk–Ulam theorem in the
form of the named input `BorsukGraphBound`; [ST20, Lemmas 14 and 16 and Propositions 15 and 17] as separate
statements (they are weaker forms of Lemma 18 and Proposition 19); in Section 10, the discussion of the basic
colouring by maxima, and, in the paragraph "Interlacing edges", the status of Conjecture 1 of Simonyi and Tardos,
the conclusion drawn from the vertices `U` (that neither `X` nor `Y` can be recoloured, so that no basic colouring
works for this edge), the remark on the second hypothesis of Lemma 5.1, and the vertices `S*` and `U_a`; and the
computations reported in the abstract and in Section 10 (the `SG(18,6)` example, the checks for `n ≤ 27`, the SAT
runs, and the colouring of `SG(12,4) − VW` found by a SAT solver); Corollary 7.4 (the reformulation of Conjecture 1
of Simonyi and Tardos) and Conjecture 10.1; the second sentence of Theorem 1.4 for `d = 6, 7` (for `k = 3` some
interlacing edge of `SG(12,3)`, respectively `SG(13,3)`, is not critical), which rests on unsatisfiable SAT instances
whose LRAT proofs were checked with `lrat-check` outside Lean (ancillary files of the note); and, in Section 9, Lemma 9.8
(the named input `KSRec`), [KS17, Theorem 1] and [KS2, Theorem 1.1] (named inputs of Theorem 1.5), the statement that `XG(n,k)` is a quadrangulation of `RP^{n−2k}`, and
Remarks 9.10 and 9.11 (the computer checks of Remark 9.11 are not used in the proof). None of these is used in the
proofs of the colouring parts.

## Building

Lean `v4.35.0` (`lean/lean-toolchain`) and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`.
The recorded build did not use `lake`: it compiled each of the 205 Lean files directly with `lean`, in the
dependency order of `lean/BUILD_ORDER.txt` (waves of files compiled in parallel, each file importing only files of
earlier waves), from an empty object directory and against a prebuilt Mathlib at that commit, with no errors and no
warnings; the only compiler output is that of the axiom check (compiler output in `build_final/`). The build ran in
two consecutive parts that continued the same object directory (waves 1–40 and the rest). The finite checks
of Theorem 1.4 run in the kernel, so the data modules take from a few seconds to about two minutes each, and up to
about 15 GB of memory. Five declarations of `SGCrit/SixC.lean` and `SGCrit/SixD.lean` (Theorem 1.3, unchanged since
version 3 of this record) raise the elaboration limit with `set_option maxHeartbeats`; no other `set_option` occurs.
`lean/lakefile.toml` is provided for convenience (`lake exe cache get && lake build`).

## Review

The statements and proofs of version 1 were reviewed by an independent auditor that did not write the code
(`audits/AUDIT_1.md`, with the response `audits/AUDIT_1_RESPONSE.md`). The new modules of version 2 were reviewed
in the same way (`audits/AUDIT_2.md`, with the response `audits/AUDIT_2_RESPONSE.md`), and so were those of version 3
(`audits/AUDIT_3.md`, with the response `audits/AUDIT_3_RESPONSE.md`). The new modules of version 4 were reviewed in
two parts: the named inputs from the Borsuk graph bound (`audits/AUDIT_4A.md`, with the response
`audits/AUDIT_4A_RESPONSE.md`), and Lemmas 6.1 and 6.2 in general with the example in `SG(12,4)` (`audits/AUDIT_4B.md`,
with the response `audits/AUDIT_4B_RESPONSE.md`). The contraction lemma was reviewed against the author's draft of
it (written before version 4 of the note and called "the contract" in that review; there the lemma is called
Lemma C') in `audits/AUDIT_5A.md`, with the response `audits/AUDIT_5A_RESPONSE.md`. The statements of Corollary 7.3 and Theorem 1.4 and the proofs for
`d = 5, 6` were reviewed in `audits/AUDIT_5B.md` (response `audits/AUDIT_5B_RESPONSE.md`), and the proof for `d = 7`
together with the fixes of the first review in `audits/AUDIT_5C.md` (response `audits/AUDIT_5C_RESPONSE.md`). The
second sentence of Theorem 1.4 for `d = 5` (version 6) was reviewed in `audits/AUDIT_6A.md` (response
`audits/AUDIT_6A_RESPONSE.md`), and Section 9 of version 5 of the note (Theorem 1.5) in `audits/AUDIT_6B.md` (response
`audits/AUDIT_6B_RESPONSE.md`). The definitions of [KS2] and their identification with Section 9 (version 7) were
reviewed against the text of [KS2] in `audits/AUDIT_7A.md` (response `audits/AUDIT_7A_RESPONSE.md`). The audit reports
of versions 5, 6 and 7 refer to the Lean tree, the build records and the working log of the record by neutral
descriptions; their findings and verdicts are unchanged.

## Acknowledgement

Generative AI tools were used to write code, run analyses and draft text; the author directed the work and takes
full responsibility for its content. The audit reports in `audits/` are independent readings of the Lean sources
against the note by AI agents that did not write the code.
