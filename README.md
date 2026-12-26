# SGCrit — Lean 4 check of "Critical edges of Schrijver graphs"

A Lean 4 / Mathlib formalization of the main results of the note below. **With no named input**: Theorems 1.1, 1.2 and
1.3; Theorem 1.4 (i) (for `d = 5, 6, 7, 8` and `k > ⌊d/2⌋`, an edge of `SG(2k+d,k)` is critical if and only if it is
interlacing), Theorem 1.4 (ii) for `d = 5` (the interlacing edge of `SG(9,2)` joining `{1,5}` and `{3,7}` is not critical) and
Theorem 1.4 (iii) (for `k ≥ 6`, an edge of `SG(2k+9,k)` is critical if and only if it is interlacing, and an interlacing edge
`VW` of `SG(19,5)` is critical if some two elements outside `V ∪ W` are consecutive); Theorem 4.2 and Corollary 4.3 (for every
`d ≥ 1` and `k > d(d+1)/2`, an interlacing edge `VW` of `SG(2k+d,k)` is critical if no two elements outside `V ∪ W` are
consecutive), and Theorem 4.4, a more general form of Theorem 4.2, with Lemma 4.5; Lemmas 3.1, 5.1, 6.1, 6.2 and 7.1 and Corollary 7.3;
Example 2.2 and the example in `SG(12,4)` of Section 11.
The two results from the literature that earlier versions of this record took as hypotheses, the lower
bound of Lovász and Schrijver and Theorem 20 of Simonyi and Tardos, are proved here by a combinatorial argument, without
the Borsuk–Ulam theorem. Also with no named input: the graph `XG(n,k)` of Kaiser and Stehlík has chromatic number
`n − 2k + 2`, and every edge of it is critical (Propositions 9.13 and 9.16; cf. Theorem 1.1 of arXiv:2007.09204); and the
ordered version of Schrijver's theorem: Theorem 1.6 (the subgraph `LG(n,k)` of `SG(n,k)` has chromatic number
`n − 2k + 2`, and for even `n` also circular chromatic number `n − 2k + 2`), Corollary 1.7, Proposition 10.7 and Corollary
10.8. **With one named input**, the recursion of Kaiser and Stehlík for the labels of `QG(n,k)` (Lemma 9.8): Theorem 1.5,
that is, `QG(n,k) = XG(n,k)` and every edge of `QG(n,k)` is critical, except for its statement that `XG(n,k)` is a
quadrangulation; for the graph defined in Lean by that recursion this has no named input. What is not formalized is
listed at the end of "How the proof follows the note". The finite case checks of Theorem 1.4 (colourings, vertex lists,
the coverage of all interlacing edges, and for part (ii) a refutation of a SAT instance, checked by a checker
proved sound in Lean) are checked by the Lean kernel.

> Tejasvi Singh Tomar, *Critical edges of Schrijver graphs* (2026), version 8. https://doi.org/10.5281/zenodo.25524986 (this DOI covers all versions of the note)

Theorem, lemma and example numbers refer to that version of the note (versions 1–3 were titled *Edges at regular
vertices of Schrijver graphs are critical*; the numbers of the theorems and of the results of Sections 1–8 are the same
in versions 4 to 8; version 5 added Section 9, on the projective quadrangulations of Kaiser and Stehlík, version 6
proves Theorem 1.5 there directly, with Lemma 9.10 to Proposition 9.13 new, and version 7 adds Proposition 9.16 at the
end of Section 9 and a new Section 10, so that the remarks are Section 11 there (Section 10 in versions 5 and 6) and
Conjecture 10.1 is Conjecture 11.1; version 8 adds Theorem 4.2 to Lemma 4.5 at the end of Section 4 and the cases `d = 8`
and `d = 9` of Theorem 1.4, and it states Conjecture 11.1 in a weaker form). In version 8 Theorem 1.4 has three parts. In versions 4 to 7 it
has two sentences, for `d = 5, 6, 7`; they are contained in parts (i) and (ii). The Lean files and the passages below that were
written for these versions speak of the first and the second sentence of Theorem 1.4. The Lean statements were compared with
the version whose `main.tex` has sha256 `1a82f19efb30753de507d097d3917b6d20b4e10ba85f05448c0078f1a714577a`.

Version 12 of this record accompanies version 8 of the note, as version 11 does. It adds Theorem 4.4 and Lemma 4.5 with no named input (statement in
`SGCrit/SpecN.lean`, proof in `SGCrit/Shape/ChainKey.lean`, `ChainStuck.lean`, `ChainCol.lean` and `ChainThm.lean`): an interlacing edge
`VW` of `SG(n,k)` is critical if `C_n[V ∪ W]` has a component with `t ≥ n − 2k + 2` elements, and if long runs of elements outside
`V ∪ W` occur only at places that the theorem allows; see "Theorem 4.4 (version 12)" below.

The Lean files of version 11 are unchanged in version 12, except the root module `SGCrit.lean` and the axiom check. The statements of the
earlier versions, with their hypotheses, are kept; those of versions 1–7 are described below under "Statements of the earlier
versions".

License: Apache-2.0 (see `LICENSE`).

## Results with no named input (version 8)

The cycle `C_n` has vertex set `Fin n = {0, …, n−1}`; the note's `[n] = {1, …, n}` corresponds via `i ↦ i − 1`.
The vertices of the Schrijver graph `SG(n,k)` are the independent `k`-subsets of `C_n`, and two vertices are
adjacent when they are disjoint. A vertex `V` is regular if it meets every three cyclically consecutive elements. An edge
`e` of a graph `G` is critical if `χ(G − e) < χ(G)`. These definitions are in `SGCrit/Spec.lean`. An edge `XY` is
interlacing if between any two elements of `X` (in the cyclic order of `C_n`) there is an element of `Y`, and vice versa.
For the two ends of an edge this says that the elements of `X` and `Y` alternate along `C_n`, which is how the note states
it. This definition is in `SGCrit/Spec2.lean`. The statements below are in `SGCrit/SpecI.lean` unless another file is
named, and the theorems are in the namespace `SGCrit.Fan` (file `SGCrit/Fan/Thms.lean`) unless another name is given.

- **Schrijver's theorem** (1978), the chromatic number: `sg_chromatic : stmt_sg_chromatic`: `χ(SG(n,k)) = n − 2k + 2` for
  all `n ≥ 2k ≥ 2`. The lower bound is `schrijver : SchrijverBound` (stated in `SGCrit/Spec.lean`). That `SG(n,k)` is
  vertex-critical, which Schrijver also proved, is not stated.
- **Theorem 20 of Simonyi and Tardos** (*On 4-chromatic Schrijver graphs: their structure, non-3-colorability, and critical
  edges*, Acta Math. Hungar. 161 (2020); numbered as in arXiv:1912.03724v1, as in the note): `ST20_all : stmt_ST20_all`: an
  edge of `SG(n,k)` that is not interlacing is not critical, for all `n` and `k`; `ST20_chromatic_all` and
  `ST20_strong_all`: for `n ≥ 2k ≥ 2`, after deleting all non-interlacing edges at one vertex the chromatic number is still
  `n − 2k + 2`.
- **Theorem 1.1**: `critical_all : stmt_critical_all`: every edge `VW` of `SG(n,k)` with `V` regular is critical.
- **Theorem 1.2**: `thm12_all : stmt_thm12_all`: for every `k ≥ 1`, an edge of `SG(2k+3,k)` is critical if and only if it
  is interlacing.
- **Theorem 1.3**: `thm13_all : stmt_thm13_all`: for every `k ≥ 3`, an edge of `SG(2k+4,k)` is critical if and only if it
  is interlacing.
- **Theorem 1.4 (i) for `d = 5, 6, 7`** (the first sentence in versions 4 to 7): `thm14_all_567`: for every `k > ⌊d/2⌋`, an edge of `SG(2k+d,k)` is
  critical if and only if it is interlacing.
- **Theorem 1.4 (ii) for `d = 5`** (part of the second sentence in versions 4 to 7): `SGCrit.thm14_second_5` and `SGCrit.d5_edge` (version 6, stated in
  `SGCrit/SpecE.lean`): the interlacing edge of `SG(9,2)` joining `{1,5}` and `{3,7}` is not critical.
- **Lemmas 5.1, 6.1, 6.2 and 7.1**, criticality: `lemma51_critical_all`, `lemma61_critical_all`, `lemma62_critical_all`,
  `lemmaC_all`. Their colouring parts, the colouring parts of Theorems 1.1–1.4 and Corollary 7.3 had no named input before
  (see "Statements of the earlier versions").
- **The example in `SG(12,4)` of Section 11**: `example124_all`: the edge joining `{1,3,7,9}` and `{2,4,8,10}` is critical.
- **Example 2.2**: `SGCrit.Example.example_2_2`. In `SG(9,3)` with `V = {1,4,7}` and `W = {2,6,9}`, the special
  edge `{X, Y}` with `X = {1,4,6}`, `Y = {2,7,9}` has `c_e = 5` of type B and `Z_e = Y`.

## Theorem 1.5 (versions 8 and 9)

The statements are in `SGCrit/SpecH.lean`, `SGCrit/SpecJ.lean` and, new in version 9, `SGCrit/SpecK.lean`, the proofs in the
namespace `SGCrit.QGXG` (`SGCrit/QGXG/ConvRec.lean`, `SGCrit/QGXG/Thm15Rec.lean`, `SGCrit/QGXG/CoreDown.lean`,
`SGCrit/QGXG/ColInd.lean`, `SGCrit/QGXG/Crit.lean`; new in version 9: `SGCrit/QGXG/Low/`, `SGCrit/QGXG/CritAll.lean`). The definitions
of `XG(n,k)`, `QG(n,k)` and the recursion are described under "Statements of the earlier versions".

- **The named input** `KSRecEq`: the recursion of Lemma 9.8 with its inclusions in both directions, as far as they are used
  (`KSRec`, from version 6 of this record, and `KSRecInv` for the opposite ones). It follows from Lemma 9.8 as stated in version 6 of the
  note; it leaves out the non-singularity condition in `E_3`, which is not needed. It describes the construction of [KS17,
  Section 4] and is not proved here; the documentation of `KSRecInv` says from which steps the opposite inclusions come.
- **The equality** (Proposition 9.11): `thm15_rec : stmt_thm15_rec`: `QG(n,k) = XG(n,k)` for `k ≥ 1` and `n ≥ 2k + 1`,
  with the recursion as the only named input; `thm15_ks2_rec` states it for the graph `XG(n,k)` defined as in [KS2].
- **The equality with no named input**, for the graph defined in Lean by the recursion (`QG labK n k`, with the labels `labK`
  of `SGCrit/QGXG/Lab.lean`): `thm15_lab : stmt_thm15_lab`. That this graph is `QG(n,k)` as constructed in [KS17] is what the
  named input says.
- **The homomorphism** (Corollary 9.12), with no named input: `core_down`: for `k ≥ 2`, `X ↦ core(X) − 1` maps edges of
  `XG(n,k)` to edges of `XG(n−2,k−1)`.
- **The colouring** (Proposition 9.13; cf. [KS2, Theorem 1.1]), with no named input: `xg_colouring : stmt_xg_colouring`: for
  `k ≥ 1` and every edge `AB` of `XG(n,k)`, the graph `XG(n,k) − AB` has a proper colouring with `n − 2k + 1` colours;
  `xgks_colouring` states it for the graph defined as in [KS2].
- **The chromatic number** (Proposition 9.16; version 9), with no named input: `xg_chromatic : stmt_xg_chromatic`:
  `χ(XG(n,k)) = n − 2k + 2` for `k ≥ 1` and `n ≥ 2k`. The lower bound is `xg_not_colorable` (for `n ≥ 2k + 1`,
  `Low.not_colorable`); the upper bound is `xg_colorable`, of version 6.
- **Edge-criticality** (version 9), with no named input: `xg_critical_all : stmt_xg_critical_all`: for `k ≥ 1`, every edge of
  `XG(n,k)` is critical. `xgks_all : stmt_xgks_all` states the chromatic number and this for the graph `XG(n,k)` as defined in
  [KS2] (cf. [KS2, Theorem 1.1]).
- **Theorem 1.5 with the recursion as its only named input** (version 9): `thm15_all : stmt_thm15_all`: for `k ≥ 1` and
  `n ≥ 2k + 1`, `QG(n,k) = XG(n,k)`, `χ(QG(n,k)) = n − 2k + 2`, and every edge of `QG(n,k)` is critical.
  `lab_all : stmt_lab_all` states the same for the graph defined in Lean by the recursion, with no named input.
- **The forms of version 8** with a lower bound for the chromatic number as a hypothesis are kept: `xg_critical` and
  `xgks_critical` (if `χ(XG(n,k)) ≥ n − 2k + 2`, then every edge of `XG(n,k)` is critical), `qg_critical_rec` (with the
  recursion and `χ(QG(n,k)) ≥ n − 2k + 2`, [KS17, Theorem 1], every edge of `QG(n,k)` is critical), and `critical_rec` (with
  [KS2, Theorem 1.1] in place of the lower bound).

The statement of Theorem 1.5 that `XG(n,k)` is a quadrangulation of `RP^{n−2k}` is not formalized.

[KS17] is T. Kaiser and M. Stehlík, *Schrijver graphs and projective quadrangulations*, arXiv:1604.01582; [KS2] is T.
Kaiser and M. Stehlík, *Edge-critical subgraphs of Schrijver graphs II: The general case*, arXiv:2007.09204v1.

## Theorem 1.6 and Corollary 1.7 (version 10)

The statements are in `SGCrit/SpecL.lean`, the proofs in the namespace `SGCrit.Ordered` (`SGCrit/Ordered/`). They have no
named input. As in Section 9, the vertices are subsets of `[n] = {1, …, n}` (`SGCrit.QGXG.Vtx`, in `SGCrit/SpecF.lean`): the
vertices of `LG(n,k)` are those of `SG(n,k)`.

- **The relation** `Arrow A B`, written `A → B` in the note, for finite subsets `A` and `B` of a linear order: `A` and `B` are
  disjoint; some element of `A` is smaller than all elements of `B`; and if `b < b'` are elements of `B` with no element of
  `A ∪ B` strictly between them, then `b` is larger than all elements of `A`. In the graph `LG n k`, `A` and `B` are adjacent
  if `A → B` or `B → A`.
- **Theorem 1.6**: `thm16 : stmt_thm16`, which consists of
  - the first statement, `lg_chromatic : stmt_lg_chromatic`: `χ(LG(n,k)) = n − 2k + 2` for all `n ≥ 2k ≥ 2`. The lower bound is
    `lg_not_colorable`; the upper bound is the colouring by the largest element (`colorable_of_disjoint`);
  - the second statement, `lg_circular : stmt_lg_circular`: if `n` is even, then `n − 2k + 2` is also the circular chromatic
    number of `LG(n,k)`, that is, the least real number `r` for which there is a map `f` from the vertices to `[0, r)` with
    `1 ≤ |f(u) − f(v)| ≤ r − 1` for every edge `uv` (`IsCircular`; this is the definition in the note).
- **Corollary 1.7**: `cor17 : stmt_cor17`: let `S` be a set of `t + 2k − 1` elements of a linear order, `k, t ≥ 1`, and let its
  `k`-subsets be coloured with `t` colours. Then there are disjoint `k`-subsets `A` and `B` of `S` of the same colour with
  `A → B`.
- **Proposition 10.7**: `lg_zigzag : stmt_lg_zigzag`: with `t = n − 2k + 2`, for every proper colouring of `LG(n,k)` there are
  vertices `w_1, …, w_t` with increasing colours such that `w_i` and `w_j` are adjacent whenever `i − j` is odd.
- **Corollary 10.8**: part (1) is `lg_local : stmt_lg_local`: for every proper colouring some vertex and its neighbours have at
  least `⌈t/2⌉ + 1` colours, so the local chromatic number of `LG(n,k)` is at least `⌈t/2⌉ + 1`; part (2) is `lg_circular`.
- **The lemmas of Tucker and Fan** (Lemma 10.4), stated in `SGCrit/Ordered/Tucker.lean` and `SGCrit/Ordered/Fan.lean`: `tucker_int`
  and `fan_int`, for labels `±1, …, ±m`; `tucker` and `fan` are the forms for labels that are given by a sign and a number.

For `k = 2` the first statement of Theorem 1.6 and Corollary 1.7 are Lemma 3.7 and Theorem 2.11 of J. Barát, A. Gyárfás and G.
Tóth, *Monochromatic spanning trees and matchings in ordered complete graphs*, J. Graph Theory 105 (2024) 523–541 (numbered
as in arXiv:2210.10135v2). For the Kneser graphs `KG(n,k)`, Proposition 10.7 is due to K. Fan (*Evenly distributed subsets of
S^n and a combinatorial application*, Pacific J. Math. 98 (1982) 323–325); for `SG(n,k)` it is a case of the zig-zag theorem of
G. Simonyi and G. Tardos (*Local chromatic number, Ky Fan's theorem, and circular colorings*, Combinatorica 26 (2006)
587–626), who also proved the bound for the local chromatic number. For `KG(n,k)` and `SG(n,k)` with even `n` the circular
chromatic number was determined by F. Meunier (*A topological lower bound for the circular chromatic number of Schrijver
graphs*, J. Graph Theory 49 (2005) 257–261) and by Simonyi and Tardos, and for `KG(n,k)` with any `n` by P.-A. Chen (*A new
coloring theorem of Kneser graphs*, J. Combin. Theory Ser. A 118 (2011) 1062–1071).

Lemmas 10.1 to 10.3 as stated in the note, Remark 10.6 and Propositions 10.9 to 10.12 are not formalized.

## Critical edges for `d = 8`, `d = 9` and every `d` (version 11)

All statements of this section have no named input. For an edge `VW` of `SG(n,k)` let `d = n − 2k` and `D = [n] ∖ (V ∪ W)`, a set
with `d` elements. "Consecutive" is meant in the cycle `C_n`.

- **Theorem 1.4 (i) for `d = 8`**: `SGCrit.thm14_all_8 : SGCrit.stmt_thm14_all 8`: for every `k ≥ 5`, an edge of `SG(2k+8,k)` is critical if and
  only if it is interlacing. Colouring part: `SGCrit.thm14_colouring_8`: for every interlacing edge `VW`, the graph
  `SG(2k+8,k) − VW` has a proper colouring with nine colours.
- **Theorem 1.4 (iii), first sentence**: `SGCrit.d9_critical : SGCrit.stmt_from 9 6`: for every `k ≥ 6`, an edge of `SG(2k+9,k)` is critical if and
  only if it is interlacing. Colouring part (ten colours): `SGCrit.d9_colouring`.
- **Theorem 1.4 (iii), second sentence**: `SGCrit.d9_five_critical : SGCrit.stmt_nineteen_five`: an interlacing edge `VW` of `SG(19,5)` is critical if
  some two elements of `D` are consecutive. Colouring part: `SGCrit.d9_five_colouring`. For the other interlacing edges of
  `SG(19,5)`, `C_n[V ∪ W]` has eight components with one element and one with two; they are the 19 rotations of one edge. Whether
  they are critical is open, and the record makes no statement about them.
- **Theorem 4.2**: `SGCrit.Shape.long_critical : SGCrit.Shape.stmt_long`: if `VW` is an interlacing edge of `SG(n,k)`, no two
  elements of `D` are consecutive, and `V ∪ W` contains `d + 2` consecutive elements, then `VW` is critical. Colouring part:
  `SGCrit.Shape.long_colouring`.
- **Corollary 4.3**: `SGCrit.Shape.isolated_critical : SGCrit.Shape.stmt_isolated`: for every `d ≥ 1` and every `k > d(d+1)/2`, every
  interlacing edge `VW` of `SG(2k+d,k)` such that no two elements of `D` are consecutive is critical. Colouring part:
  `SGCrit.Shape.isolated_colouring`.

For `d = 8` and `d = 9`, that an edge which is not interlacing is not critical is [ST20, Theorem 20] (`ST20_all` above).

## Theorem 4.4 (version 12)

The statement is in `SGCrit/SpecN.lean`; it has no named input. Let `VW` be an interlacing edge of `SG(n,k)`, `d = n − 2k` and
`D = [n] ∖ (V ∪ W)`. In Theorem 4.2 no two elements of `D` are consecutive. Theorem 4.4 allows long runs of `D`, with conditions on the
special edges.

- A special edge `{X, Y}` consists of two disjoint vertices contained in `V ∪ W` (`SGCrit.Shape.SpecialEdge`). If `X` agrees with `V`, and `Y` with
  `W`, on the first `t` positions, then `FirstFlip t V W X Y q` says that `q` is the first position in `V ∪ W` where it is the other way
  round. If the first `t` positions are the component `P_0` of the theorem, this is the smallest element of `Q_e`.
- `ChainForm t r V W` collects the hypotheses for `P_0 = {0, …, t − 1}`: the run of `D` after `P_0` has length `r`, so that the next
  component `C_1` starts at `t + r`; `t ≥ d + 2`; for every special edge other than `{V, W}`, either `q = t + r` (that is,
  `Q_e = C_1`), or the run of `D` just before `q` has length one; and if `q = t + r` for some special edge, then `t ≥ 2r`.
- **Theorem 4.4**: `SGCrit.Shape.chain_critical : SGCrit.Shape.stmt_chain`: an interlacing edge that has this form after a rotation, or
  after a reflection and a rotation, is critical. Colouring part: `SGCrit.Shape.chain_colouring`: `SG(n,k) − VW` has a proper
  colouring with `n − 2k + 1` colours.

- **Lemma 4.5**: `SGCrit.Shape.CEdge.lemma45` (in `SGCrit/Shape/ChainStuck.lean`), for an edge in the normal form `CEdge` of
  `SGCrit/Shape/ChainKey.lean`: the vertices that meet `D` and all of whose elements in `D` are blocked have one of the forms (i), (ii)
  and (iii) of the lemma.

The Lean statement of the theorem asks only that the first `t` positions lie in `V ∪ W`; the component may begin before the position `0`.

## Statements of the earlier versions

These statements are unchanged. Those on criticality take the bound of Lovász and Schrijver (`premise_LS n k`) or
Theorem 20 of Simonyi and Tardos (`premise_ST20 n k`) as hypotheses, or the Borsuk graph bound (`BorsukGraphBound`); the
section "Results with no named input" lists the same results without these hypotheses. The statements of Section 5 are in
`SGCrit/Spec2.lean`, those of Section 6 in `SGCrit/Spec3.lean`.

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
  every special edge is `{V, W}` or `{X, Y}`; this also allows `{X, Y} = {V, W}`. `c − 1 ∈ Y` is written as: every `x`
  with `cycSucc x = c` lies in `Y`.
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

The statements above on criticality have two hypotheses, which were the named inputs of versions 1–3. `premise_LS n k` is
the lower bound of Lovász (1978) for Kneser graphs, shown by Schrijver (1978) to hold for `SG(n,k)`.
`premise_ST20 n k` is Theorem 20 of Simonyi and Tardos (*On 4-chromatic Schrijver graphs: their structure,
non-3-colorability, and critical edges*, Acta Math. Hungar. 161 (2020); results are numbered as in
arXiv:1912.03724v1, as in the note) for `SG(n,k)`: an edge of `SG(n,k)` that is not interlacing is not critical;
it is used only for the "only if" directions of Theorems 1.2 and 1.3. The colouring parts have no named input. Both
hypotheses are proved in version 8 (`SGCrit.Fan.schrijver`, `SGCrit.Fan.ST20_all`); version 4 derived them from the Borsuk
graph bound, as described next.

### The named inputs from the Borsuk graph bound (version 4)

The statements are in `SGCrit/Spec4.lean`.

- **The named input of version 4**: `SGCrit.BorsukGraphBound`. For `d ≥ 0` and `ε > 0`, the Borsuk graph `B(d, ε)`
  has as vertices the points of the unit sphere `S^d` of `ℝ^{d+1}`, two distinct points `x, y` being adjacent when
  `‖x + y‖ < ε` (`SGCrit.borsukGraph`; the Borsuk graphs are due to Erdős and Hajnal). Definition 7 of Simonyi and
  Tardos has no distinctness condition; this changes nothing for `ε ≤ 2` and only removes the loops that the literal
  definition has for `ε > 2`. The named input says that `B(d, ε)` has no proper colouring with `d + 1` colours. This
  is Proposition 13 of Simonyi and Tardos, an equivalent form of the Borsuk–Ulam theorem (L. Lovász, *Self-dual
  polytopes and the chromatic number of distance graphs on the sphere*, Acta Sci. Math. (Szeged) 45 (1983),
  317–323). It is not proved here, and since version 8 no result needs it.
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
  that every special edge is `{V, W}` or some `e_i`; the `e_i` may include `{V, W}`.
- **Lemma 6.2 in general position**: `SGCrit.lemma62_general : SGCrit.stmt_lemma62_general` (colouring part, with
  no named input) and `SGCrit.lemma62_general_critical : SGCrit.stmt_lemma62_general_critical` (criticality, under
  `premise_LS (2k+4) k`): if `VW` is an interlacing edge of `SG(2k+4,k)`, `D = {a, a+1, b, b+1}` with
  `fwd (a+1) b ≥ 2` (with the bound on the component ending at `a − 1`, this says that `{a, a+1}` and `{b, b+1}` are
  two separate runs; it excludes `b = a + 2`), both components of `C_n[V ∪ W]` have even size, and the component
  ending at `a − 1` has at least four
  elements, then `SG(2k+4,k) − VW` has a proper colouring with `5` colours, and `VW` is critical. The sizes of the
  components are written with `fwd`: the component from `a + 2` to `b − 1` has `fwd (a+1) b − 1` elements, and the
  one from `b + 2` to `a − 1` has `fwd (b+1) a − 1`.
- **The example in `SG(12,4)` of Section 11**: `SGCrit.example124 : SGCrit.stmt_example124`, with no named input,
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

`#print axioms` reports at most `propext`, `Classical.choice` and `Quot.sound` for each of the 194 declarations listed in
`AxiomsCheck/SGCritAxioms.lean`, which include the main theorems of all versions.

### Theorem 1.4, second sentence, for `d = 5` (version 6)

The statements are in `SGCrit/SpecE.lean`.

- **Theorem 1.4, second sentence, for `d = 5`** (with no named input):
  `SGCrit.thm14_second_5 : SGCrit.stmt_thm14_second 5`, that is, for `k = ⌊5/2⌋ = 2` some interlacing edge of `SG(9,2)` is
  not critical; and `SGCrit.d5_edge : SGCrit.stmt_d5_edge`: the vertices `{0,4}` and `{2,6}` of `SG(9,2)` (the note's
  `{1,5}` and `{3,7}`) form an interlacing edge, and this edge is not critical. The note takes this case from [ST20,
  Theorem 26]. `stmt_thm14_second d` is stated for every `d`; only `d = 5` is proved.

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

The forms of Theorem 1.5 of versions 8 and 9 are described above; the definitions and the first inclusion are those of version 6.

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
  sense of [KS2] if and only if it is in the sense of Section 9 of the note) and
  `SGCrit.QGXG.xg_eq : SGCrit.QGXG.stmt_xg_eq` (`XGks n k = XG n k`). The only step that is not a matter of form is that
  alternation read from `1` to `n` implies cyclic alternation, because `|A ∪ B| = 2k` is even
  (`SGCrit.QGXG.const_of_lin`).
- **Theorem 1.5 with the input from [KS2] stated in its definitions**:
  `SGCrit.QGXG.thm15_ks2 : SGCrit.QGXG.stmt_thm15_ks2`. Under the recursion (`KSRec`), if `χ(QG(n,k)) ≥ n − 2k + 2`
  ([KS17, Theorem 1]) and every edge of the graph `XG(n,k)` of [KS2] is critical ([KS2, Theorem 1.1]), then `QG(n,k)` is
  that graph; under the same hypotheses, two vertices are adjacent in `QG(n,k)` exactly when they form an
  almost-interlacing pair in the sense of [KS2] (`qg_adj_iff_ks2`), and every edge of `QG(n,k)` is critical
  (`qg_critical_ks2`). `KSRec` and the input from [KS17] are stated, as before, through the note's reading of the
  construction of [KS17].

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

The bounds without topology (new in version 8):

- `SGCrit/Fan/Chain.lean`: a sign vector of length `n` is given by the disjoint sets `P`, `N` of its positive and negative
  coordinates. For every sign function `σ` on the nonzero sign vectors with `σ(−A) = −σ(A)`, the number of maximal chains
  `A_1 < ⋯ < A_n` whose members have the signs `+, −, +, …` is odd (`exists_alt_chain`: there is one). This is a case of
  Ky Fan's combinatorial lemma (*A generalization of Tucker's combinatorial lemma with topological applications*, Ann. of
  Math. 56 (1952)) for the first barycentric subdivision of the boundary of the cross-polytope, with the labels
  `σ(A) · |A|`. The proof is the usual parity count, by induction on the number of coordinates in use: deleting one member
  of a chain leaves a chain that belongs to exactly two chains, obtained from each other by exchanging two consecutive
  steps or by changing the sign of the last coordinate.
- `SGCrit/Fan/Blocks.lean`: the number of sign blocks of a sign vector (the length of a longest alternating subsequence)
  never decreases when the vector is extended, and if it stays the same, so does the last sign. A sign vector with at least
  `2k` blocks contains an interlacing edge of `SG(n,k)`, one end among its positive and one among its negative coordinates.
- `SGCrit/Fan/Bound.lean`: the labelling of F. Meunier's short combinatorial proof of Schrijver's theorem (*The chromatic
  number of almost stable Kneser hypergraphs*, J. Combin. Theory Ser. A 118 (2011) 1820–1828; Section 4 of
  arXiv:0912.4748), with the last sign in place of the first and the largest colour in place of the smallest; that proof
  uses Tucker's lemma. A sign vector with fewer than `2k` blocks gets the number of its blocks as level and its last sign;
  any other gets the level `2k − 1 + q`, where `q` is the largest colour (colours `0, 1, …`) of a vertex contained in its
  positive or in its negative coordinates, and the sign of that side. Along the chain of the first item the level
  increases strictly, so some level is at least `n`, and a proper colouring needs `n − 2k + 2` colours. Of two vertices of
  colour `0` the argument uses only that they are not the two ends of an interlacing edge, which gives `q ≥ 1`. Therefore
  it also applies to the graph obtained by deleting the non-interlacing edges at one vertex `V₀`, once the colours are
  permuted so that `V₀` has colour `0`; this gives Theorem 20 of Simonyi and Tardos.
- `SGCrit/Fan/Thms.lean`: the statements of `SGCrit/SpecI.lean`, from these two bounds and the proofs of the earlier
  versions.

The first combinatorial proof of Kneser's conjecture is due to Matoušek (Combinatorica 24 (2004) 163–170), and Ziegler
(Invent. Math. 147 (2002) 671–691) gave a combinatorial proof of Schrijver's theorem. In Lean, J. P. Traverso Gianini has
proved Kneser's conjecture with an octahedral Tucker lemma (`github.com/jtraverso/kneser-lovasz`, 2026), and T. Wildberger
has formalized the lower bound for Schrijver graphs in the same way as part of a proof about odd girth
(`github.com/TWildberger/erdos-921-kst-odd-girth-chromatic`, 2026). The proof in this record was written independently of
theirs and uses neither.

Theorem 1.5 (new in version 8), following Section 9 of version 6 of the note:

- `SGCrit/QGXG/Conv.lean`: the descent (Lemma 9.10). For an almost-interlacing pair `(A, B)` of `C_n`: if `n ∉ A ∪ B`, the
  pair is almost-interlacing in `C_{n−1}` (`almostInter_pred`, `top_mem`); if `n ∈ A` and `n − 1 ∉ B`, so is the pair
  obtained by moving `n` to `n − 1` (`clone_inv`); if `n ∈ A` and `n − 1 ∈ B`, then `(core(A) − 1, core(B) − 1)` is
  almost-interlacing in `C_{n−2}` (`fill_inv`, `fill_core`). The control system stays the same, up to a shift by one and
  the removal of a pair with `c_1 = 1` in the last case.
- `SGCrit/QGXG/ConvRec.lean`: the converse inclusion of Proposition 9.11: by induction on `n`, with the descent, every
  almost-interlacing pair occurs in the parts `E_1`, `E_2`, `E_4` of the recursion (`xg_sub_qg`). `SGCrit/QGXG/Lab.lean`
  defines families of labels by the recursion and proves that they satisfy it in both directions.
- `SGCrit/QGXG/CoreDown.lean`: Corollary 9.12 (`core_down`), and fact (F2) of the proof of Proposition 9.13 in the form in
  which it is used (`no_two_above`).
- `SGCrit/QGXG/Col.lean`, `SGCrit/QGXG/ColInd.lean`: Proposition 9.13, by the induction of the note. The cases are `n = 2k`
  (`col_base`), `n ∉ A ∪ B` (`col_old`), `n ∈ A` and `n − 1 ∉ B` (`col_clone`), and `n ∈ A` and `n − 1 ∈ B` with `k = 1`
  (`col_one`), with `1 ∈ B` (`col_core`) or with `1 ∉ B` (`col_label`). In the last case the note's changed colours are the
  labels `lab₁` and `lab₂`, for the two cases of the largest element `ℓ` of the two cores. The colours are `0, …, n − 2k`.

The lower bound for `XG(n,k)` (new in version 9), following the end of Section 9 of version 7 of the note:

- `SGCrit/QGXG/Low/Cochain.lean`: functions on pairs of lists with values in `ℤ/2`, used in place of sums of simplices: the
  boundary, the prism of a vertex map, and the prism formula (`pp_dd`).
- `SGCrit/QGXG/Low/Verts.lean`: the vertex maps of the recursion of Kaiser and Stehlík, and what the maps of two consecutive
  steps do together. The new pairs of vertices are almost-interlacing, by Lemmas 9.3, 9.4 and 9.7 and Corollary 9.6
  (`up_pair`, `al_pair`, `al_be_pair`, `inner_pair`).
- `SGCrit/QGXG/Low/Rec.lean`: the chains `H(n,k)` modulo 2, as linear functionals `HF` defined by the recursion, and the
  simplices that occur in them (`HF_supp`).
- `SGCrit/QGXG/Low/Bd.lean`: the boundary of `H(n,k)` is the sum of `H(n−1,k)` and its image under the exchange of the two
  colours of the vertices (`HF_bd`).
- `SGCrit/QGXG/Low/Sign.lean`: the counting step of Ky Fan's lemma (`sg_dd`), computed with a product of `2 × 2` matrices over
  `ℤ/2` with one factor for each colour.
- `SGCrit/QGXG/Low/Bound.lean`: the lower bound (`Low.not_colorable`). `SGCrit/QGXG/CritAll.lean`: the statements of
  `SGCrit/SpecK.lean`.

The bound is part of [KS2, Theorem 1.1]. In [KS2, Section 4] it is deduced from Stiebitz's theorem on generalised Mycielski
graphs. T. Müller and M. Stehlík (*Generalised Mycielski graphs and the Borsuk–Ulam theorem*, Electron. J. Combin. 26(4)
(2019) #P4.8) gave a discrete proof of Stiebitz's theorem, with the version of Ky Fan's lemma by T. Prescott and F. E. Su
(J. Combin. Theory Ser. A 111 (2005) 257–265) for triangulated spheres that are built up from hemispheres. The proof here is
direct and uses the same method, with the same change of signs: the chains `H(n,k)` take the place of the hemispheres. They
follow the recursion of the complexes of [KS17, Section 4], but the collar is subdivided in another order, so their simplices
need not be faces of these complexes. In [KS17] the lower bound for `χ(QG(n,k))` is proved by topology.

Theorem 1.6 and Corollary 1.7 (new in version 10), following Section 10 of version 7 of the note:

- `SGCrit/Ordered/Tucker.lean`: Tucker's combinatorial lemma for sign vectors (A. W. Tucker 1946; see Matoušek and Ziegler,
  cited above), by Ky Fan's counting argument modulo 2 (Ann. of Math. 56 (1952) 431–437). The maximal chains of sign vectors on
  `m + 1` coordinates with sign `+` at the last coordinate arise from the chains on `m` coordinates by a prism and a cone
  (`HT`, `HT_bd`), and the others from these by changing all signs. This uses the functions on lists of
  `SGCrit/QGXG/Low/Cochain.lean`; the counting step is the one of version 9 (`sg_dd`). The number of the counted chains is odd
  (`ZT_sg`).
- `SGCrit/Ordered/Fan.lean`: Fan's combinatorial lemma for sign vectors: the members of a counted chain have different numbers,
  and their signs alternate in the order of the numbers (`Pr_sorted`).
- `SGCrit/Ordered/Word.lean`: the blocks of a sign vector, read from the left: its first sign and the first positions of its
  blocks. If `X ≤ Y` have different first signs, then `Y` has more blocks than `X` at every position from the first sign of `X`
  on (`more_blocks`). `arrow_vs` is Lemma 10.3 for the sets that the proof uses: `v(X)` consists of the first elements of the
  blocks `1, 3, …, 2k − 1` of `X`.
- `SGCrit/Ordered/Bound.lean`: the labelling of the note (`fs`, `lab`), Lemma 10.5 (`lab_ok`), the two bounds, and the first
  statement of Theorem 1.6. The note works with a graph `LP(n,k)` that is slightly larger than `LG(n,k)` and removes its
  isolated vertices (Lemmas 10.1 and 10.2); here `v(X)` and `v(Y)` are shown to be vertices of `SG(n,k)` whenever they are
  compared (`isV_vs`).
- `SGCrit/Ordered/Zigzag.lean`: Proposition 10.7, from Fan's lemma and the labelling, and Corollary 10.8 (1).
- `SGCrit/Ordered/Circular.lean`: the second statement of Theorem 1.6, from Proposition 10.7 for the colouring `v ↦ ⌊f(v)⌋`. Both
  parts of Corollary 10.8 are deduced from Proposition 10.7 as in the paper of Simonyi and Tardos.
- `SGCrit/Ordered/Ramsey.lean`: Corollary 1.7, with the increasing bijection from `{1, …, n}` to the given set.

Critical edges for `d = 8`, `d = 9` and every `d` (new in version 11), following Sections 4 and 8 of version 8 of the note:

- `SGCrit/Shape/Word.lean`: an interlacing edge of `SG(2k+d,k)` is described, up to rotation, by a word of `d` natural numbers with
  sum `2k`: the sizes of the components of `C_n[V ∪ W]`, with an entry `0` inside a run of elements of `D`. This is the shape
  `(s; r)` of Section 7 of the note, written as one sequence. The contraction lemma subtracts `2` from an entry `≥ 3`.
- `SGCrit/Shape/Star.lean`: certificates for colourings. A certificate consists of a word and, for every colour, a centre (a
  position) and a list of exceptions (vertices). The colour class consists of the vertices that contain the centre and meet all
  exceptions, and of the exceptions. For every position one number says, by its binary digits, which vertices contain it, so that
  a class is checked with bitwise operations. A certificate that passes the check gives a proper colouring (`good_of_scert`).
- `SGCrit/Shape/Table.lean`: these numbers by a recursion in `n` and `k`, used for `d = 9`, where the largest graph, `SG(25,8)`,
  has 35750 vertices.
- `SGCrit/Shape/Cover.lean` and `SGCrit/Shape/Zero.lean`: from finitely many words to all `k`, the colouring form of Corollary 7.3 for
  words. For `d = 8` the lowest level is `k = 5`. For `d = 9` it is `k = 6`: a word with sum `12`, an entry `0` and an entry `≥ 3`
  contracts to a word with sum `10` and an entry `0`, and these are good; the words with sum `12` and positive entries are checked
  directly.
- `SGCrit/D8/` and `SGCrit/D9/`: the data, with 596 certificates for the graphs `SG(2k+8,k)`, `2 ≤ k ≤ 7`, and 1306 certificates for
  the graphs `SG(2k+9,k)`, `1 ≤ k ≤ 8`. The kernel checks all of them (`decide +kernel`), and that every word that is needed lies
  above a rotated or reversed certified word: for `d = 8` all 19448 words with eight entries and sum `10`, and those with entries at
  most `2` and sum `12` or `14`; for `d = 9` the 19448 words with nine entries, first entry `0` and sum `10`, the 165 words with
  positive entries and sum `12`, and those with entries at most `2` and sum `12`, `14` or `16`. If all entries are `2`, the edge has a
  regular end, and Theorem 1.1 applies. The certificates were made from the colourings in the ancillary files of the note, which were
  found with a SAT solver; the proof does not depend on the solver.
- `SGCrit/Shape/LongKey.lean`, `SGCrit/Shape/LongCol.lean` and `SGCrit/Shape/LongThm.lean`: the result for every `d`. The colouring is the one
  of Section 3 of the note, with a long component of `C_n[V ∪ W]` in place of the regular end; only the key lemma has a new proof
  (`LEdge.key`), and the rest repeats `SGCrit/Special.lean` and `SGCrit/Colouring.lean`.

Theorem 4.4 (new in version 12), following the end of Section 4 of version 8 of the note, with positions `0, …, n − 1`:

- `SGCrit/Shape/ChainKey.lean`: the normal form of the edge (`CEdge`), the special edges with their first flipped position (`FlipAt`), the
  chain vertices `S_j` (`CEdge.S`) and the colours of the special vertices (`CEdge.Col`). A vertex is stuck if it meets `D` and all its
  elements in `D` are blocked. Cases A and B of Lemma 4.5 (`no_typeA`, `no_typeB`): the map of the note is given by explicit formulas,
  for the chain colours `t + j ↦ t − 2 − 2j` in Case A, and `t ↦ t − 1` and `t + j ↦ t + 1 − 2j` in Case B.
- `SGCrit/Shape/ChainStuck.lean`: Case C (`stuck_cases`) and Lemma 4.5 (`lemma45`). With two chain colours the proof uses only the
  special edge of the smaller one. A
  special vertex disjoint from a stuck vertex is a chain vertex (`col_of_stuck`), and two stuck vertices meet (`stuck_common`).
- `SGCrit/Shape/ChainCol.lean` and `SGCrit/Shape/ChainThm.lean`: the colouring, and the theorem for all rotations and reflections.

Combinatorial proofs of Schrijver's theorem were given by Ziegler and, from Tucker's lemma, by Meunier (cited above); the
labelling used here is similar to Meunier's, as explained in Section 10 of the note. For another proof of an octahedral
Tucker lemma in Lean see the work of J. P. Traverso Gianini cited above.

Not formalised: Remark 4.1 (after the proof of Theorem 1.1 in Section 4); the remark after the proof of Theorem 1.3 (the case `k = 2`, by
[ST20, Theorem 26]); [ST20, Proposition 13], the Borsuk–Ulam theorem in the form of the hypothesis `BorsukGraphBound` of
version 4 (no longer used by the main results); [ST20, Lemmas 14 and 16 and Propositions 15 and 17] as separate
statements (they are weaker forms of Lemma 18 and Proposition 19); the remark after Corollary 1.7 that the number
`t + 2k − 1` is best possible; in Section 10, the unnumbered statements at its beginning (the form of the word of
`A ∪ B`, the cases `k ≤ 2` and `n ≤ 2k + 1`), Lemmas 10.1 and 10.2, Lemma 10.3 for other choices of one element from
each block, Remark 10.6, the remark after Corollary 10.8 that the condition on `n` cannot be dropped (for `k ≥ 2` the
graph `LG(2k+1,k)` is a cycle with circular chromatic number `2 + 1/k`), and Propositions 10.9 to 10.12; in Section 11,
the discussion of the basic colouring by maxima, and, in the paragraph "Interlacing edges", the status of Conjecture 1
of Simonyi and Tardos, the conclusion drawn from the vertices `U` (that neither `X` nor `Y` can be recoloured, so that
no basic colouring works for this edge), the remark on the second hypothesis of Lemma 5.1, and the vertices `S*` and
`U_a`; and the computations reported in the abstract and in Section 11 (the `SG(18,6)` example, the checks for `n ≤ 27`,
the SAT runs, and the colouring of `SG(12,4) − VW` found by a SAT solver); Corollary 7.4 (the reformulation of
Conjecture 1 of Simonyi and Tardos) and Conjecture 11.1; the remarks after Theorems 4.2 and 4.4, among them the example in
`SG(23,7)`; for `d = 9`, whether the remaining interlacing edges of `SG(19,5)` are
critical (this is open); Theorem 1.4 (ii) for `d = 6, 7` (for `k = 3`
some interlacing edge of `SG(12,3)`, respectively `SG(13,3)`, is not critical), which rests on unsatisfiable SAT
instances whose LRAT proofs were checked with `lrat-check` outside Lean (ancillary files of the note); and, in Section
9, Lemma 9.8 (the named input `KSRecEq`; in the forms of versions 6 and 7 only one direction, `KSRec`; the lower bound
for `χ(QG(n,k))`, [KS17, Theorem 1], follows from it in version 9, by `thm15_all`), the statement that `XG(n,k)` is a
quadrangulation of `RP^{n−2k}`, and Remarks 9.14 and 9.15 (the computer checks of Remark 9.15 are not used in the
proof). None of these is used in the proofs of the colouring parts.

## Building

Lean `v4.35.0` (`lean/lean-toolchain`) and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`.
The recorded build did not use `lake`: it compiled each of the 320 Lean files directly with `lean`, in the
dependency order of `lean/BUILD_ORDER.txt` (waves of files compiled in parallel, each file importing only files of
earlier waves), from an empty object directory and against a prebuilt Mathlib at that commit, with no errors and no
warnings; the only compiler output is that of the axiom check (compiler output in `build_final/`). The build ran in
two consecutive parts that continued the same object directory (waves 1–99 and the rest). The finite checks
of Theorem 1.4 run in the kernel, so the data modules take from a few seconds to about two minutes each, and up to
about 15 GB of memory. Five declarations of `SGCrit/SixC.lean` and `SGCrit/SixD.lean` (Theorem 1.3, unchanged since
version 3 of this record) raise the elaboration limit with `set_option maxHeartbeats`; no other `set_option` occurs.
`lean/lakefile.toml` is provided for convenience (`lake exe cache get && lake build`).

## Review

The statements and proofs of version 1 were reviewed by an independent auditor that did not write the code
(`audits/AUDIT_1.md`, with the response `audits/AUDIT_1_RESPONSE.md`). The new modules of version 2 were reviewed in the
same way (`audits/AUDIT_2.md`, with the response `audits/AUDIT_2_RESPONSE.md`), and so were those of version 3
(`audits/AUDIT_3.md`, with the response `audits/AUDIT_3_RESPONSE.md`). The new modules of version 4 were reviewed in two
parts: the named inputs from the Borsuk graph bound (`audits/AUDIT_4A.md`, with the response
`audits/AUDIT_4A_RESPONSE.md`), and Lemmas 6.1 and 6.2 in general with the example in `SG(12,4)` (`audits/AUDIT_4B.md`,
with the response `audits/AUDIT_4B_RESPONSE.md`). The contraction lemma was reviewed against the author's draft of it
(written before version 4 of the note and called "the contract" in that review; there the lemma is called Lemma C') in
`audits/AUDIT_5A.md`, with the response `audits/AUDIT_5A_RESPONSE.md`. The statements of Corollary 7.3 and Theorem 1.4
and the proofs for `d = 5, 6` were reviewed in `audits/AUDIT_5B.md` (response `audits/AUDIT_5B_RESPONSE.md`), and the
proof for `d = 7` together with the fixes of the first review in `audits/AUDIT_5C.md` (response
`audits/AUDIT_5C_RESPONSE.md`). The second sentence of Theorem 1.4 for `d = 5` (version 6) was reviewed in
`audits/AUDIT_6A.md` (response `audits/AUDIT_6A_RESPONSE.md`), and Section 9 of version 5 of the note (Theorem 1.5) in
`audits/AUDIT_6B.md` (response `audits/AUDIT_6B_RESPONSE.md`). The definitions of [KS2] and their identification with
Section 9 (version 7) were reviewed against the text of [KS2] in `audits/AUDIT_7A.md` (response
`audits/AUDIT_7A_RESPONSE.md`). The new parts of version 8 were reviewed in `audits/AUDIT_8A.md` (the bounds without
topology and the statements of `SGCrit/SpecI.lean`) and `audits/AUDIT_8B.md` (Theorem 1.5 from the recursion, with the
inclusions of the recursion checked against the text of [KS17]) and `audits/AUDIT_8C.md` (the colouring of `XG(n,k)`
without an edge), with the responses `audits/AUDIT_8A_RESPONSE.md`, `audits/AUDIT_8B_RESPONSE.md` and
`audits/AUDIT_8C_RESPONSE.md`; they compared the Lean files with version 5 of the note, and the follow-up in
`audits/AUDIT_8C.md` with version 6. The new modules of version 9 were reviewed in `audits/AUDIT_9A.md` (response
`audits/AUDIT_9A_RESPONSE.md`), and those of version 10 in `audits/AUDIT_10A.md` (response
`audits/AUDIT_10A_RESPONSE.md`). The new parts of version 11 were reviewed in `audits/AUDIT_11A.md` (Theorem 1.4 (i) for `d = 8`, Theorem 4.2
and Corollary 4.3; response `audits/AUDIT_11A_RESPONSE.md`) and `audits/AUDIT_11B.md` (Theorem 1.4 (iii); response
`audits/AUDIT_11B_RESPONSE.md`); they compared the Lean files with version 7 of the note and with the proofs that are now in version 8.
The new parts of version 12 were reviewed in `audits/AUDIT_12A.md` (response `audits/AUDIT_12A_RESPONSE.md`).
The audit reports of versions 5 to 12 refer to the Lean tree, the build records and the
working log of the record by neutral descriptions, and two side remarks on the literature are left out of
`audits/AUDIT_8B.md`; the findings and verdicts are unchanged.

## Versions

Record versions 1–4 accompany versions 1–3 of the note, version 5 accompanies version 4, versions 6 and 7 accompany
version 5, version 8 accompanies version 6, versions 9 and 10 accompany version 7, and versions 11 and 12 accompany version 8. Version 1 has Theorem 1.1. Version 2
added Section 5 of the note (Theorem 1.2 and Lemma 5.1), version 3 Section 6 (Theorem 1.3 and Lemmas 6.1 and 6.2).
Version 4 derived the two named inputs of versions 1–3 from the Borsuk graph bound, and added Lemma 6.1 for any number
of colours, Lemma 6.2 in general position and the example in `SG(12,4)`. Version 5 added Section 7 (the contraction
lemma) and the first sentence of Theorem 1.4 for `d = 5, 6, 7`. Version 6 added Theorem 1.5 of Section 9 and the second
sentence of Theorem 1.4 for `d = 5`. Version 7 added the definitions of [KS2] and their identification with those of the
note. Version 8 proved, with no named input, the results that versions 4–7 derive from the Borsuk graph bound, and
Proposition 9.13, and it proved the equality of Theorem 1.5 from the recursion alone. Version 9 added Proposition 9.16 and,
with it, that every edge of `XG(n,k)` is critical. Version 10 added Theorem 1.6, Corollary 1.7, Proposition 10.7 and
Corollary 10.8. Version 11 added the cases `d = 8` and `d = 9` of Theorem 1.4, and Theorem 4.2 and Corollary 4.3.
Version 12 added Theorem 4.4 and Lemma 4.5. In versions 5 to 12 the Lean files of the version before are unchanged, except the root module, the axiom
check and documentation strings.

## Acknowledgement

Generative AI tools were used to write code, run analyses and draft text; the author directed the work and takes
full responsibility for its content. The audit reports in `audits/` are independent readings of the Lean sources
against the note by AI agents that did not write the code.
