import SGCrit.Main
import SGCrit.Example
import SGCrit.Five
import SGCrit.SixE
import SGCrit.FromBU
import SGCrit.Lemma61Gen
import SGCrit.Example124
import SGCrit.Contract
import SGCrit.Thm14All
import SGCrit.D5W
import SGCrit.QGXG.Thm15
import SGCrit.QGXG.Thm15KS2
import SGCrit.QGXG.Thm15Rec
import SGCrit.QGXG.Crit
import SGCrit.QGXG.CritAll
import SGCrit.Fan.Thms
import SGCrit.Ordered.Ramsey
import SGCrit.Ordered.Circular
import SGCrit.Shape.LongThm
import SGCrit.Shape.ChainThm
import SGCrit.D8All
import SGCrit.D9All

/-!
# Critical edges of Schrijver graphs

Root module. The statements of Theorem 1.1 are in `SGCrit.Spec`; Theorem 1.1 is proved in `SGCrit.Main`
(`SGCrit.colouring`, `SGCrit.critical`, `SGCrit.critical_of_SchrijverBound`); `SGCrit.Example` checks Example 2.2. The
statements of Section 5 (Theorem 1.2, five-chromatic Schrijver graphs, and Lemma 5.1) are in `SGCrit.Spec2`; they are
proved in `SGCrit.Lemma51` (`SGCrit.lemma51`, `SGCrit.lemma51_critical`) and `SGCrit.Five` (`SGCrit.colouring5`,
`SGCrit.thm12`). The statements of Section 6 (Theorem 1.3, six-chromatic Schrijver graphs, and the forms of Lemmas 6.1
and 6.2 that its proof uses) are in `SGCrit.Spec3`; they are proved in `SGCrit.Lemma61` (`SGCrit.lemma61`),
`SGCrit.Lemma62` (`SGCrit.lemma62`) and `SGCrit.SixE` (`SGCrit.colouring6`, `SGCrit.thm13`). The statements added in
version 4 of this Lean record (which accompanied version 3 of the note): the named inputs from the Borsuk graph bound of
[ST20, Section 4.1], are in `SGCrit.Spec4`; Gale's lemma is proved in `SGCrit.Gale` (`SGCrit.gale_stmt`), the
homomorphisms from Borsuk graphs in `SGCrit.BorsukHom`, and the named inputs and Theorems 1.1–1.3 with the single named
input `BorsukGraphBound` in `SGCrit.FromBU` (`SGCrit.schrijver_BU`, `SGCrit.ST20_strong_BU`, `SGCrit.ST20_chromatic_BU`,
`SGCrit.ST20_BU`, `SGCrit.critical_BU`, `SGCrit.thm12_BU`, `SGCrit.thm13_BU`). The further statements of version 4 of
this Lean record (Lemma 6.1 as stated in the note, Lemma 6.2 in general position, and the example in `SG(12,4)` of
Section 9 of version 4 of the note, Section 7 of version 3) are in `SGCrit.Spec5`; they are proved in `SGCrit.Lemma61Gen`
(`SGCrit.lemma61_gen`, `SGCrit.lemma61_gen_critical`), `SGCrit.Lemma62Gen` (`SGCrit.lemma62_general`,
`SGCrit.lemma62_general_critical`) and `SGCrit.Example124` (`SGCrit.example124`, `SGCrit.example124_critical`). Versions
of this Lean record and of the note: record versions 1–4 accompany versions 1–3 of the note (version 4 of the record,
whose new results are in `SGCrit.Spec4` and `SGCrit.Spec5`, accompanies version 3 of the note); record version 5
accompanies version 4 of the note, *Critical edges of Schrijver graphs* (versions 1–3 were titled *Edges at regular
vertices of Schrijver graphs are critical*), which adds Section 7 (a contraction lemma) and Section 8 (Theorem 1.4) and
moves the remarks to Section 9. Lemma 7.1 of version 4 of the note (the contraction lemma) is stated in `SGCrit.SpecC`
and proved in `SGCrit.Contract` (`SGCrit.lemmaC`, `SGCrit.lemmaC_critical`, `SGCrit.lemmaC_BU`). Corollary 7.3 (level
form) and Theorem 1.4 are stated in `SGCrit.SpecD`; Corollary 7.3 is proved as `SGCrit.cor73` (`SGCrit.Thm14`), and the
first sentence of Theorem 1.4 for `d = 5, 6, 7` in `SGCrit.Thm14`, `SGCrit.D6Thm`, `SGCrit.D7Thm` and `SGCrit.Thm14All`
(`SGCrit.thm14_colouring_567` with no named input, `SGCrit.thm14_BU_567` with the Borsuk graph bound as the only named
input). Their finite checks (vertex lists, colouring certificates and coverage of all interlacing edges) are checked in
the kernel (`decide +kernel`, modules `SGCrit.D5.*`, `SGCrit.D6.*`, `SGCrit.D7.*`). The second sentence of Theorem 1.4
for `d = 5` (the edge of `SG(9,2)` joining `{1,5}` and `{3,7}`, which the note takes from [ST20, Theorem 26]) is stated
in `SGCrit.SpecE` and proved with no named input in `SGCrit.D5W` (`SGCrit.d5_edge`, `SGCrit.thm14_second_5`): an LRAT
refutation (`SGCrit.D5WSteps`) of a clause list generated in Lean (`SGCrit.D5WGen`) is checked in the kernel
(`SGCrit.D5WCheck`) by a checker with a soundness proof (`SGCrit.Rup`), and `SGCrit.D5WSem` turns colourings into
satisfying assignments. For `d = 6, 7` the second sentence rests on LRAT proofs checked outside Lean and is not
formalized. Section 9 of version 5 of the note (the projective quadrangulations of Kaiser and Stehlík, Theorem 1.5:
`QG(n,k) = XG(n,k)`) is formalized in `SGCrit.QGXG.*`, which uses the note's numbering `[n] = {1, …, n}` of Section 9.
The statements are in `SGCrit.SpecF` and `SGCrit.SpecG`. Lemmas 9.1–9.3 (`SGCrit.QGXG.parity`, `SGCrit.QGXG.profile`,
`SGCrit.QGXG.L1`) and the closure lemmas 9.4–9.7 (`SGCrit.QGXG.L2`, `SGCrit.QGXG.L3`, `SGCrit.QGXG.cor_L3`,
`SGCrit.QGXG.L4`) are proved with no named input; Lemma 9.9 (`SGCrit.QGXG.disj`) and the induction in the proof of
Theorem 1.5 (`SGCrit.QGXG.qg_sub_xg`, `SGCrit.QGXG.qg_le_xg`) take Lemma 9.8, the recursion of Kaiser and Stehlík, as the
named input `SGCrit.QGXG.KSRec`; Theorem 1.5 (`SGCrit.QGXG.thm15`) takes in addition [KS17, Theorem 1] and [KS2, Theorem
1.1] as named inputs. There `XG n k` is defined from Section 9 of the note, which identifies its alternators with those
of [KS2, Section 3], and so its almost-interlacing pairs with those of [KS2]. The definitions of [KS2] are stated as
written there in `SGCrit.QGXG.KS2`, and the identification of the almost-interlacing pairs of [KS2] with those of the
note is proved (`SGCrit.QGXG.KS2.almostInter_iff`, `SGCrit.QGXG.xg_eq`); `SGCrit.SpecG` states Theorem 1.5 with the named
input [KS2, Theorem 1.1] about the graph of [KS2] (proved: `SGCrit.QGXG.thm15_ks2`; also `SGCrit.QGXG.qg_adj_iff_ks2` and
`SGCrit.QGXG.qg_critical_ks2`). The statement that `XG(n,k)` is a quadrangulation of `RP^{n-2k}` is not formalized.
Record version 6 accompanies version 5 of the note, which adds Section 9 (the projective quadrangulations of Kaiser and
Stehlík, Theorem 1.5) and moves the remarks, including the example in `SG(12,4)` (Section 9 of version 4), to Section 10;
it also adds the second sentence of Theorem 1.4 for `d = 5`. Record version 7 adds the definitions of [KS2] and the
identification above (`SGCrit.QGXG.KS2`, `SGCrit.SpecG`, `SGCrit.QGXG.Thm15KS2`).

Record version 8 accompanies version 6 of the note, which proves Theorem 1.5 directly. This record proves, with no named
input, the results that its versions 4 to 7 derive from the Borsuk graph bound: `SGCrit.Fan.Chain` proves a parity lemma
for chains of sign vectors (a case of the combinatorial lemma of Ky Fan), `SGCrit.Fan.Blocks` and `SGCrit.Fan.Bound`
derive a lower bound for colourings from it, and `SGCrit.Fan.Thms` proves the statements of `SGCrit.SpecI`:
`χ(SG(n,k)) = n - 2k + 2` (Schrijver; `SGCrit.Fan.schrijver`, `SGCrit.Fan.sg_chromatic`), [ST20, Theorem 20]
(`SGCrit.Fan.ST20_all`, `SGCrit.Fan.ST20_strong_all`, `SGCrit.Fan.ST20_chromatic_all`), Theorems 1.1, 1.2 and 1.3
(`SGCrit.Fan.critical_all`, `SGCrit.Fan.thm12_all`, `SGCrit.Fan.thm13_all`), the first sentence of Theorem 1.4 for
`d = 5, 6, 7` (`SGCrit.Fan.thm14_all_567`), the criticality forms of Lemmas 5.1, 6.1, 6.2 and 7.1, and the criticality of
the edge of `SG(12,4)` of Section 10 of versions 5 and 6 of the note, Section 11 of version 7 (`SGCrit.Fan.example124_all`).

For Section 9 it follows version 6 of the note. The equality `QG(n,k) = XG(n,k)` (Proposition 9.11) has one named input, the
recursion of Lemma 9.8 with its inclusions in both directions (`SGCrit.QGXG.KSRecEq`): `SGCrit.QGXG.Conv` proves the descent
(Lemma 9.10) and `SGCrit.QGXG.ConvRec` the converse inclusion; the statements are in `SGCrit.SpecH` (`SGCrit.QGXG.thm15_rec`,
`SGCrit.QGXG.thm15_ks2_rec`). For the graph defined in Lean by the recursion (`SGCrit.QGXG.Lab`) the equality has no named
input (`SGCrit.QGXG.thm15_lab`). `SGCrit.QGXG.CoreDown` proves that `X ↦ core(X) - 1` is a homomorphism from `XG(n,k)` to
`XG(n-2,k-1)` (Corollary 9.12). `SGCrit.QGXG.Col` and `SGCrit.QGXG.ColInd` construct, with no named input, a proper colouring
of `XG(n,k)` without an edge with `n - 2k + 1` colours (Proposition 9.13; cf. [KS2, Theorem 1.1]). The statements are in
`SGCrit.SpecJ`, their proofs in `SGCrit.QGXG.Crit`; there every edge of `QG(n,k)` is critical with two named inputs, the
recursion and the lower bound `χ(QG(n,k)) ≥ n - 2k + 2` ([KS17, Theorem 1]) (`SGCrit.QGXG.qg_critical_rec`).

Record version 9 accompanies version 7 of the note, which adds Proposition 9.16 and a new Section 10 (an ordered version of
Schrijver's theorem, with Theorem 1.6 and Corollary 1.7); the remarks are Section 11 there.
`SGCrit.QGXG.Low.*` proves the lower bound `χ(XG(n,k)) ≥ n - 2k + 2`
(Proposition 9.16) with no named input, by counting modulo 2 along the recursion of Kaiser and Stehlík: `SGCrit.QGXG.Low.Rec`
and `SGCrit.QGXG.Low.Bd` define the chains and compute their boundary, and `SGCrit.QGXG.Low.Sign` has the counting step of
Fan's lemma. With the colourings of `SGCrit.QGXG.xg_colorable` and of Proposition 9.13 this gives `χ(XG(n,k)) = n - 2k + 2` and
that every edge of `XG(n,k)` is critical, with no named input (`SGCrit.QGXG.xg_chromatic`, `SGCrit.QGXG.xg_critical_all`; for
the graph as defined in [KS2], `SGCrit.QGXG.xgks_all`), and Theorem 1.5, without the statement on the quadrangulation, has the
recursion of Lemma 9.8 as its only named input (`SGCrit.QGXG.thm15_all`). The statements are in `SGCrit.SpecK`, their proofs in
`SGCrit.QGXG.CritAll`. The recursion itself and the statement that `XG(n,k)` is a quadrangulation of `RP^{n-2k}` are not proved
here.

Record version 10 also accompanies version 7 of the note. It adds, with no named input, Theorem 1.6 (`SGCrit.Ordered.thm16`): for
`n ≥ 2k ≥ 2` the graph `LG(n,k)` has chromatic number `n - 2k + 2` (`SGCrit.Ordered.lg_chromatic`), and for even `n` also circular
chromatic number `n - 2k + 2` (`SGCrit.Ordered.lg_circular`); Corollary 1.7 (`SGCrit.Ordered.cor17`); and, from Section 10,
Proposition 10.7 (`SGCrit.Ordered.lg_zigzag`) and Corollary 10.8 (1) (`SGCrit.Ordered.lg_local`). The statements are in
`SGCrit.SpecL`. `SGCrit.Ordered.Tucker` and `SGCrit.Ordered.Fan` prove the combinatorial lemmas of Tucker and Fan for sign vectors,
Lemma 10.4 (`SGCrit.Ordered.tucker_int`, `SGCrit.Ordered.fan_int`), by counting modulo 2 with the functions on lists of
`SGCrit.QGXG.Low.Cochain` and the sign count of `SGCrit.QGXG.Low.Sign`; `SGCrit.Ordered.Word` proves the case of Lemma 10.3 in
which `A` and `B` consist of the first elements of the blocks (`SGCrit.Ordered.arrow_vs`); `SGCrit.Ordered.Bound` proves Lemma 10.5
(`SGCrit.Ordered.lab_ok`) and the first statement of Theorem 1.6, `SGCrit.Ordered.Zigzag` Proposition 10.7 and Corollary 10.8 (1),
`SGCrit.Ordered.Circular` the second statement of Theorem 1.6, and `SGCrit.Ordered.Ramsey` Corollary 1.7. Lemmas 10.1 to 10.3 as
stated in the note, Remark 10.6 and Propositions 10.9 to 10.12 are not formalized.

Record version 11 accompanies version 8 of the note. It adds results on critical edges, with no named input; the statements are in
`SGCrit.SpecM`, and in `SGCrit.SpecI` for `d = 8`. In version 8 of the note Theorem 1.4 has three parts; its first and second sentence in
versions 4 to 7, for `d = 5, 6, 7`, are contained in parts (i) and (ii).
* Theorem 1.4 (i) for `d = 8`: for every `k ≥ 5`, an edge of `SG(2k+8,k)` is critical if and only if it is interlacing
  (`SGCrit.thm14_all_8`; colouring part `SGCrit.thm14_colouring_8`).
* Theorem 1.4 (iii), `d = 9`: for every `k ≥ 6`, an edge of `SG(2k+9,k)` is critical if and only if it is interlacing
  (`SGCrit.d9_critical`; colouring part `SGCrit.d9_colouring`). For `k = 5`, an interlacing edge `VW` of `SG(19,5)` is critical if some two
  elements outside `V ∪ W` are consecutive (`SGCrit.d9_five_critical`). The other interlacing edges of `SG(19,5)` are the rotations of one
  edge; nothing is proved about them.
* Theorem 4.2 and Corollary 4.3: an interlacing edge `VW` of `SG(2k+d,k)`, `d ≥ 1`, such that no two elements outside `V ∪ W` are
  consecutive is critical if `V ∪ W` contains `d + 2` consecutive elements (`SGCrit.Shape.long_critical`), in particular if
  `k > d(d + 1)/2` (`SGCrit.Shape.isolated_critical`). Theorem 4.4 and Lemma 4.5 follow in record version 12.
`SGCrit.Shape.Word` describes an interlacing edge of `SG(2k+d,k)`, up to rotation and reflection, by the word of the `d` component sizes
(`0` inside a run of elements outside `V ∪ W`), on which the contraction lemma acts by subtracting `2` from an entry `≥ 3`.
`SGCrit.Shape.Star` checks colourings whose classes are stars with few exceptions, by bitwise operations on numbers that describe all
vertices at once; `SGCrit.Shape.Table` computes these numbers for `d = 9` by a recursion in `n` and `k`; `SGCrit.Shape.Cover`
and `SGCrit.Shape.Zero` reduce all levels `k` to finitely many words. The data are in `SGCrit.D8.*` and `SGCrit.D9.*`.
`SGCrit.Shape.LongKey`, `SGCrit.Shape.LongCol` and `SGCrit.Shape.LongThm` prove the result for every `d` with the colouring of Section 3
of the note, where a long component of `C_n[V ∪ W]` takes the place of the regular end.

Record version 12 adds Theorem 4.4 and Lemma 4.5 of version 8 of the note, with no named input: a long run of elements outside `V ∪ W` may
follow the long component, under conditions on the lengths of the runs and on the special edges (`SGCrit.Shape.chain_critical`; statement
in `SGCrit.SpecN`; colouring part `SGCrit.Shape.chain_colouring`). For the special edges whose first flipped component comes just after this
run, the colouring uses a chain of further special vertices (`SGCrit.Shape.ChainKey`). Lemma 4.5 (`SGCrit.Shape.CEdge.lemma45` in
`SGCrit.Shape.ChainStuck`) describes the vertices that meet the complement of `V ∪ W` and all of whose elements there are blocked;
`SGCrit.Shape.ChainCol` has the colouring, and `SGCrit.Shape.ChainThm` the theorem.
-/
