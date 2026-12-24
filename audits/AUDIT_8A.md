# Audit 8A of version 8 of the library, Part A: the lower bounds with no named input (questions A1 to A4)

Reviewer: independent, fresh context. Date: 2026-12-24 (UTC).

## Verdict

**SOUND WITH FIXES** (documentation only).

There are no blocking findings. The statements of `SGCrit/SpecI.lean` say what the note says, with no hidden hypothesis, and
none of them is vacuous. The combinatorial proof of the two bounds is correct: I re-derived every step by hand and tested every
step with small programs of my own. The description of the parity lemma as a case of Ky Fan's lemma is correct. No text says that
the two bounds are not proved. One passage of the root module says more about Theorem 1.5 than is proved (S1). The other findings
are nits.

## Scope and method

* Read in full: `Chain.lean`, `Blocks.lean`, `Bound.lean` and `Thms.lean` in `SGCrit/Fan`, all statement files `Spec*.lean`,
  `GaleComb.lean`, `FromBU.lean`, `Main.lean`, `Thm14.lean`, `Thm14All.lean`, `Example124.lean`, the root module and the axiom
  check. Of the other files that `Thms.lean` uses I read the end results. I read the whole note.
* `Spec.lean`, `Spec2.lean` and `Spec4.lean` differ from version 7 only in comments; with the comments removed they are
  identical. So the definitions are those of version 7. No definition in the new files reuses the name of a key notion.
* I did not compile anything. I rely on the stated result that the new modules compile and use at most the three standard axioms.
* [ST20] was not available. Statements about its Theorem 20 rest on the note's citation and on an earlier review of this library
  whose author had read the source. The remarks on the literature (Fan 1952, Matoušek 2004, Ziegler 2002) are from memory.

## Findings

### Blocking

None.

### Should fix

**S1. `SGCrit.lean:84-88` (text on version 8): the claim about Theorem 1.5 is too strong.**
The text says "It also proves Theorem 1.5 without [KS17, Theorem 1] and [KS2, Theorem 1.1]: the converse inclusion follows from
the recursion of Lemma 9.8, with its inclusions in both directions, by an induction".
* Without those two theorems only the equality `QG(n,k) = XG(n,k)` is obtained. Theorem 1.5 of the note also says that `QG(n,k)`
  is edge-critical and that `XG(n,k)` is a quadrangulation of `RP^{n-2k}`. Edge-criticality still takes [KS2, Theorem 1.1] as an
  input (`stmt_critical_rec`, `SGCrit/SpecH.lean:17`), and the quadrangulation is not formalized.
* Part (2) of Lemma 9.8 of the note is one inclusion, `EB(n,k) ⊆ E_1 ∪ E_2 ∪ E_3 ∪ E_4`. "The recursion of Lemma 9.8, with its
  inclusions in both directions" reads as if the lemma contained both. The opposite inclusions `E_1, E_2, E_4 ⊆ EB(n,k)` are a
  further input about the construction of [KS17] (`KSRecInv`), and the new proof depends on them.

Suggested text: "It also proves the equality `QG(n,k) = XG(n,k)` of Theorem 1.5 without [KS17, Theorem 1] and [KS2, Theorem 1.1].
The named input is then the recursion of Lemma 9.8 with the inclusions in both directions. The note states part (2) of the lemma
only as an inclusion; the opposite inclusions are a further statement about the construction of [KS17] (`KSRecInv`), not proved
here. The converse inclusion follows from them by an induction (`SGCrit.QGXG.Conv`, `SGCrit.QGXG.ConvRec`). That every edge of
`QG(n,k)` is critical still uses [KS2, Theorem 1.1] (`SGCrit.QGXG.critical_rec`), and the quadrangulation is not formalized."
The phrase "with its inclusions in both directions" is also in `SGCrit/SpecF.lean:30` and `SGCrit/SpecH.lean:11` (Part B).

### Nits

**N1. `SGCrit/Fan/Chain.lean:437`, docstring of `cnt_eq_one`: "The number of alternating maximal chains is odd."**
Read literally this is false. By the antipode there are as many maximal chains with the signs `-, +, -, …` as with `+, -, +, …`,
so for `n ≥ 1` the number of all alternating chains is even; and the header (lines 21-22) uses "alternates" for words with either
first sign. The theorem also covers every `m ≤ n`, not only the maximal chains on all coordinates.
Fix: "The number of chains on the first `m` coordinates with the signs `+, -, +, …` is odd; for `m = n` these are the maximal
chains with these signs." Also line 348: the docstring of `flip` speaks of step `m`, but the argument is called `M`.

**N2. `SGCrit.lean:76-77`: "It proves the results of the note that used the Borsuk graph bound with no named input".**
The note never uses the Borsuk graph bound; it uses Schrijver's theorem and [ST20, Theorem 20]. The bound was the named input of
versions 4 to 7 of this library. The sentence can also be read as "used the bound with no named input".
Fix: "It proves, with no named input, the results that versions 4 to 7 of this record derive from the Borsuk graph bound:".

**N3. The version ranges do not agree.**
* `SGCrit/SpecI.lean:8`: "Earlier versions of this record derive …" holds for versions 4 to 7 only. In versions 1 to 3 the two
  statements were named inputs themselves, as `SGCrit/Spec4.lean:7` says.
* `SGCrit/Spec.lean:58-59`: `premise_LS` "is a hypothesis in the statements of versions 1–7", while lines 63-64 say that
  `SchrijverBound` was a named input "in versions 1–3". Moreover `premise_LS` is still a hypothesis in version 8, in
  `stmt_critical` and in the other relative statements.
* `SGCrit/Spec4.lean:14` and `:48`: `BorsukGraphBound` is called the named input "of version 4"; it was that of versions 4 to 7.

Fix for `Spec.lean:58-59`: "It is a hypothesis of `stmt_critical` and of the other statements relative to named inputs. Versions 4
to 7 derive it from the Borsuk graph bound (`stmt_schrijver`), and version 8 proves it (`SGCrit.Fan.schrijver`)."

**N4. Where and how the statements of `SpecI` are proved.**
* `SGCrit/SpecI.lean:24`: "They are proved in `SGCrit.Fan.Bound` and `SGCrit.Fan.Thms`." All of them are proved in
  `SGCrit.Fan.Thms`; `Bound` contains the common lower bound `not_colorable`.
* `SGCrit/Fan/Thms.lean:11-13`: "The other statements of `SGCrit.SpecI` follow from the proofs of the earlier versions, which use
  these two bounds only." This does not fit `ST20_strong_all`, which is proved from `not_colorable`, nor `sg_chromatic` and
  `ST20_chromatic_all`, which combine the lower bounds with the colouring `sg_colorable`. Also `ST20_all` is not a bound, and it
  follows from `ST20_strong_all`.

Fix for `Thms.lean`: "`schrijver` and `ST20_strong_all` follow from `SGCrit.Fan.not_colorable`, which has no named input. Together
with the colouring `sg_colorable` they give the chromatic numbers and `ST20_all`. The other statements of `SGCrit.SpecI` follow
from the proofs of the earlier versions, which use only `SchrijverBound` and `stmt_ST20_all` as inputs."

**N5. `SGCrit/SpecI.lean:13-14, 29`, `SGCrit/Fan/Thms.lean:93`, `SGCrit.lean:79`: "Schrijver's theorem".**
The statement is `χ(SG(n,k)) = n - 2k + 2`. Schrijver (1978) also proved that `SG(n,k)` is vertex-critical, and the note cites
both parts. The library neither states nor proves the second part.
Fix: add once, in the header of `SpecI.lean`, "(the chromatic number; that `SG(n,k)` is vertex-critical is not stated here)".

**N6. `SGCrit/Spec3.lean:13-20`, `SGCrit/Spec5.lean`, `SGCrit/SpecC.lean:15-16`, `SGCrit/SpecD.lean:19`: no pointer to version 8.**
These files state Theorems 1.3 and 1.4 and Lemmas 6.1, 6.2 and 7.1 relative to named inputs. All they say is true, but unlike
`Spec.lean`, `Spec2.lean` and `Spec4.lean` they do not say that these inputs are no longer needed.
Fix: one line in each header, for instance "Since version 8 these named inputs are not needed: see `SGCrit.SpecI`."

**N7. `SGCrit/Spec2.lean:70-71` and `SGCrit/Spec5.lean:19-20` (older text): the generalisations are empty.**
The files say that allowing `{X,Y} = {V,W}` in Lemma 5.1, and `{V,W}` among the `e_i` in Lemma 6.1, "slightly generalises" the
lemmas. Neither case can occur.
* Lemma 5.1: if `{V,W}` is the only special edge, then `C_n[V ∪ W]` is one path, or two paths with `σ = 1` and `σ = -1`. In both
  cases the two neighbours of a single element `c` between paths lie in different ends of `VW`.
* Lemma 6.1: if both neighbours of `c_i` lie in the same end of `VW`, then `VW` is not interlacing, so it is not critical by
  [ST20, Theorem 20]. The conclusion of the lemma would then be false, so its hypotheses cannot hold.

Fix (optional): "this also allows `{X,Y} = {V,W}`, which does not occur under the hypotheses".

**N8. `SGCrit/SpecI.lean:94-95`, docstring of `stmt_lemmaC_all`.** It does not say what `V'`, `W'` and `x` are, while the other
docstrings name the statement whose hypotheses they use.
Fix: "under the hypotheses of `stmt_lemmaC` (`x, x + 2 ∈ V`, `x + 1 ∈ W`, and `V'`, `W'` are `V ∖ {x}`, `W ∖ {x + 1}` read in
`C_{n-2}`), if …".

**N9 (optional). `SGCrit/Fan/Chain.lean:15-17` and `SGCrit/Fan/Bound.lean:19-20`: references by name and year only.**
`Spec2.lean` gives the full reference for [ST20]; the same would help here. From memory, to be checked: K. Fan, "A generalization
of Tucker's combinatorial lemma with topological applications", Ann. of Math. 56 (1952), 431-437; J. Matoušek, "A combinatorial
proof of Kneser's conjecture", Combinatorica 24 (2004), 163-170; G. M. Ziegler, "Generalized Kneser coloring theorems with
combinatorial proofs", Invent. Math. 147 (2002), 671-691.

## Answers

### A1. Do the statements of `SpecI.lean` say what the note says?

Yes.

| Statement | In the note | Comparison |
|---|---|---|
| `stmt_critical_all` | Theorem 1.1 | the same; it includes `n = 2k`, where the graph is a single edge |
| `stmt_thm12_all` | Theorem 1.2 | the same, for all `k ≥ 1` |
| `stmt_thm13_all` | Theorem 1.3 | the same, for all `k ≥ 3` |
| `stmt_thm14_all d`, `d = 5, 6, 7` | Theorem 1.4, first sentence | the same; `d / 2 < k` is `k > ⌊d/2⌋` |
| `stmt_lemma51_critical_all` | Lemma 5.1 | equivalent (see N7) |
| `stmt_lemma61_critical_all` | Lemma 6.1 | equivalent (see N7); if `T` has at least `k` elements, the truncated difference is 0 and the condition is false, as in the note |
| `stmt_lemma62_critical_all` | Lemma 6.2 | the same; the conditions on the distances say that `{a,a+1}` and `{b,b+1}` are two separate runs, that both paths are even, and that the one ending at `a - 1` has at least 4 elements |
| `stmt_lemmaC_all` | Lemma 7.1, last sentence | the same; `pre x V` is `V ∖ {x}` read in `C_{n-2}` from `x + 2` on |
| `stmt_example124_all` | Section 10, `SG(12,4)` | the same edge, with positions shifted by one |

*Hidden hypotheses.* None. The theorems in `Thms.lean` are proofs of closed propositions. The two conditions on the numbers in
`Bound.lean` are explicit hypotheses of `not_colorable` and are proved at each use.

*Vacuity.* None. For the lemmas I counted cases that satisfy the hypotheses (see the end of this report). The conclusions are not
automatic either: in `SG(8,2)` two of the eight orbits of interlacing edges are not critical, as the note says.

*Definitions.* `SGVert`, `CycIndep`, `SG`, `IsRegular`, `Interlacing`, `IsCriticalEdge`, `premise_LS` and `premise_ST20` agree with
the note. `Interlacing` is stated by distances; for two disjoint `k`-sets it is equivalent to "the elements alternate along
`C_n`": each of the `k` arcs between consecutive elements of `X` contains an element of `Y`, hence exactly one. For `k = 1` every
edge is interlacing in both readings. `SGminus n k V₀` removes exactly the non-interlacing edges at `V₀`. Degenerate cases do no
harm: for `k = 0` there is one vertex and no edge, for `n < 2k` there is no edge, and the statements on chromatic numbers assume
`n ≥ 2k ≥ 2`.

### A2. Are `stmt_sg_chromatic`, `stmt_ST20_chromatic_all` and `stmt_ST20_all` the cited theorems?

`stmt_sg_chromatic` is `χ(SG(n,k)) = n - 2k + 2` for all `n ≥ 2k ≥ 2`, the part of Schrijver's theorem that the note uses. The
vertex-criticality is not included (N5). `stmt_ST20_all` is what the note cites as [ST20, Theorem 20]: no non-interlacing edge is
critical. `stmt_ST20_chromatic_all` is the stronger second part, which the note does not cite: deleting all non-interlacing edges
at one vertex leaves the chromatic number `n - 2k + 2`. It implies `stmt_ST20_all`. The earlier review quotes the source as saying
that the chromatic number "is still `n - 2k + 2`", which agrees.

### A3. The mathematics

*Deletion count.* Let `v_j` say that place `j` of a word of `m + 1` signs has the sign `(-1)^j`. Deleting place `i` gives
`+, -, +, …` if and only if `v_j` holds for `j < i` and fails for `j > i`. If all `v_j` hold, only `i = m` works. If none holds,
only `i = 0` works. If the first `a` hold and the other `b` fail, with `a, b ≥ 1`, exactly `i = a - 1` and `i = a` work.
Otherwise no `i` works. So the number is odd exactly when `v` is constant, that is, when the word alternates.

*The step from `m` to `m + 1`.* Take the chains for which the coordinates after `m` come last, in their order and with sign `+`,
and the coordinate `m` has sign `+`. Count the pairs (chain, place `i ≤ m`) for which deleting place `i` from the signs of
`A_0, …, A_m` gives `+, -, +, …`.
* By chains, the number is congruent to the number of these chains with signs `+, -, …` plus the number with signs `-, +, …`. The
  antipode on the coordinates `0, …, m` turns the second set into the chains with signs `+, -, …` in which `m` has sign `-`. The
  sum is `cnt(m + 1)`.
* By places, for `i < m` the exchange of the steps `i` and `i + 1` changes only `A_i`. It has no fixed point and keeps the sign of
  `m`, so the number is even. For `i = m`, changing the sign of the coordinate added at step `m` changes only `A_j` with
  `j ≥ m`. It leaves the set only if that coordinate is `m` itself, and those chains are the ones counted by `cnt(m)`.

So `cnt(m + 1) = cnt(m)` modulo 2. Since `cnt(0) = 1`, the number of maximal chains with signs `+, -, +, …` is odd.

*Ky Fan's lemma.* The description is correct. The nonzero sign vectors are the vertices of the first barycentric subdivision of
the boundary of the cross-polytope, and the maximal chains are its top simplices. The labels `λ(A) = σ(A)|A|` are antisymmetric.
Two different comparable vectors have labels of different absolute value, so no edge has labels with sum 0. Fan's lemma says that
the number of top simplices with labels `k_1, -k_2, k_3, …`, `1 ≤ k_1 < k_2 < …`, is odd. Here `|A_j| = j + 1`, so these are the
chains with `σ(A_j) = (-1)^j`.

*Level and sign.* With at least `2k` blocks the vector contains an interlacing pair, whose numbers differ, so the largest number
is at least 1. The largest numbers on the two sides differ, since equal nonzero numbers on disjoint vertices are excluded. This
gives antisymmetry. For monotonicity: below `2k` blocks the level is the number of blocks; it grows, or it stays equal with the
same last sign. Passing to `2k` blocks or more raises the level from at most `2k - 1` to at least `2k`. Above that, the largest
number does not decrease, and if it changes sides it strictly increases. By `exists_level` some level is at least `n ≥ 2k`, so it
has the form `2k - 1 + q`, and `q ≥ n - 2k + 1`.

*From colourings to `not_colorable`.* A proper colouring of `SG(n,k)` has no two disjoint vertices of the same colour. After
deleting the non-interlacing edges at `V₀` and moving the colour of `V₀` to 0, two disjoint vertices of the same colour form a
deleted edge, so one of them is `V₀` and the colour is 0. Interlacing edges are not deleted. So both conditions hold.

### A4. Is any text inaccurate, or does any text still say that the bounds are not proved?

No text says that Schrijver's bound or [ST20, Theorem 20] is not proved. "Not proved" now refers only to `BorsukGraphBound`
(`SGCrit/Spec4.lean:51`, correct), to the recursion of [KS17], and to the remark on the two readings of "interlacing"
(`SGCrit/Spec2.lean:15`). The files that still speak of named inputs describe theorems that do have them (N6). The inaccuracies I
found are S1 and N1 to N5. S1 should be corrected before release.

## Independent checks

All programs were written from the mathematical statements. All checks passed.

* Deletion count: all 16,382 words of length 1 to 13.
* Parity lemma: all antisymmetric sign functions for `n = 1, 2, 3` (2, 16 and 8192 of them) and random ones for `n = 4, 5, 6`
  (400, 30 and 2). The counts are odd for every `m ≤ n`. The exchange and the change of the last sign were tested as involutions
  without fixed points, and the two counts of the induction step were compared, for all these functions (for `n = 3`, for 512 of
  them). The antipode was tested as a map for `n ≤ 5`.
* Ky Fan's lemma with general labels for `n ≤ 4`, and equality of the two counts for the labels `σ(A)|A|`.
* Blocks, level and sign for `n ≤ 7` and all `k`, on all sign vectors, with random numbers that satisfy the two conditions. The
  number of blocks is the length of a longest alternating subsequence. In `exists_pair` the converse also holds.
* `not_colorable` by exhaustive search: no numbers at most `n - 2k` exist for `n ≤ 7` and all `k`, nor for
  `(n,k) = (8,2), (8,3), (9,3), (9,4), (10,4)`. For `n ≤ 7`, numbers at most `n - 2k + 1` exist, so the bound is sharp there.
* The step from colourings: 768 random proper colourings of graphs with the non-interlacing edges at one vertex deleted.
* Definitions, written out literally, against the note for `n ≤ 11`, and `pre` in Lemma 7.1 in 3714 cases.
* Hypotheses against the note's wording: Lemma 5.1 for `n ≤ 10` (satisfied 268 times, never with `{X,Y} = {V,W}`); Lemma 6.1 for
  `n ≤ 12` and at most three `e_i` (satisfied by 1645 edges with a fixed element in `V`, by 303 of them with at least two colours,
  never with `{V,W}` among the `e_i`); Lemma 6.2 for `k ≤ 5` (satisfied 152 times).
* Exact colourings: Theorem 1.2 for `k = 1, 2, 3`; Theorem 1.1 and both parts of [ST20, Theorem 20] on ten graphs, the largest
  being `SG(9,3)` and `SG(10,4)`.

## Follow-up (2026-12-24, after the fixes)

**Verdict: the library files are SOUND, and all findings above are resolved. The README text for version 8 needs one correction (F1).**

I compared the changed files with those I had reviewed. In the files of Part A only comments changed; the code is identical. The one
code change elsewhere removes an unused hypothesis from the auxiliary lemma `base_eq` in `SGCrit/QGXG/ConvRec.lean`.

| Finding | Result |
|---|---|
| S1 | Resolved in the root module, and in `SpecF.lean` and `SpecH.lean`: only the equality is claimed, the opposite inclusions are named as a further input, and what still needs [KS2, Theorem 1.1] or is not formalized is stated. |
| N1 | Resolved, both docstrings. |
| N2 | Resolved. |
| N3 | Resolved in `SpecI.lean`, `Spec.lean` and `Spec4.lean`. |
| N4 | Resolved in `SpecI.lean` and `Thms.lean`. |
| N5 | Resolved in `SpecI.lean` and the root module. |
| N6 | Resolved in all four files. |
| N7 | Resolved in both files. |
| N8 | Resolved (for the line break see F5). |
| N9 | Resolved; the references agree with what I know. |

### New points

**F1 (should fix). README, "The bounds without topology", item on `Bound.lean`: "Two vertices of colour `0` are never compared."**
This is false. The argument does use that the two ends of an interlacing edge do not both have colour `0`: this is what makes the
largest colour `q` positive and decides the sign. If two vertices of colour `0` were never compared, the argument would also cover the
graph with all edges at `V₀` deleted. But that graph can be coloured with `n - 2k + 1` colours, because `SG(n,k)` is vertex-critical.
I confirmed this by computation for every `V₀` in `SG(6,2)`, `SG(7,2)`, `SG(8,3)` and `SG(9,3)`; in the colourings found, the
argument fails at an interlacing pair of colour `0`. The header of `Bound.lean` states the two conditions correctly.
Suggested text: "Of two vertices of colour `0` the argument uses only that they are not the two ends of an interlacing edge, which
gives `q ≥ 1`. Therefore it also applies to the graph obtained by deleting the non-interlacing edges at one vertex `V₀`, once the
colours are permuted so that `V₀` has colour `0`; this gives Theorem 20 of Simonyi and Tardos."

**F2 (to check). `Bound.lean:21-23` and the README: the labelling "of F. Meunier's … proof …, with the largest colour in place of
the smallest".** I had no access to the paper. As I remember it, the sign below `2k` blocks is that of the first nonzero entry,
while `Bound.lean` takes the last, and the proof uses Tucker's octahedral lemma, not a parity count. If the first of these is right, the
colour is not the only difference, and the text should say so (reading the word from the other end exchanges the two choices).

**F3 (nit). README, first paragraph: "The two results from the literature that the note uses for these theorems".** The note uses more
for them: [ST20, Proposition 21] in the proofs of Theorems 1.2 and 1.3, and [ST20, Theorem 26] for the second sentence of Theorem 1.4
with `d = 5`. Fix: "The two results from the literature that earlier versions of this record took as hypotheses".

**F4 (nit). README, two places where a qualification is missing that the Lean files now have.**
* "The equality of Theorem 1.5 needs only the recursion": add "with the opposite inclusions added". Two inputs were dropped, but the
  remaining one became stronger.
* "Schrijver's theorem (1978)": add that this is the chromatic number, and that vertex-criticality is not stated.

**F5 (cosmetic).** `SpecI.lean:96-97`: the line break inside `x, x + 2 ∈ V` puts "+ 2" at the start of a line, which is shown as a list
item in rendered documentation. `SpecI.lean:10-11` has a broken line, and four lines of the README are not wrapped (11, 128, 498, 536).

### What I checked in the README

The list of files changed since version 7 is exact. The axiom check has 99 lines, as stated. Every declaration and file named in the
parts on version 8 exists. The reasons given for the opposite inclusions agree with [KS17, Section 4], steps (B1) to (B9) and (K1) to
(K3), including the special construction for `n = 2k + 2`. I did not check the remarks on the two other Lean developments.

The response says that the whole library was built again after these changes. I had no build record later than the changes, so I
could not confirm this.
