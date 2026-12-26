# Audit 9A: the lower bound for the chromatic number of XG(n,k)

Reviewed:

- the statements in `SGCrit/SpecK.lean`;
- their proofs in `SGCrit/QGXG/CritAll.lean` and in `Cochain.lean`, `Sign.lean`, `Verts.lean`, `Rec.lean`, `Bd.lean`, `Bound.lean` of `SGCrit/QGXG/Low/`;
- the definitions that these files use (`SGCrit/QGXG/Basic.lean`, `Move.lean`, `L4a.lean`, `KS2.lean`, `Rec.lean`, `ConvRec.lean`, `Lab.lean`,
  `SGCrit/SpecF.lean`, `SpecG.lean`, `SpecH.lean`, `SpecJ.lean`) and the statements of the earlier lemmas that they use;
- all changes against version 8: the documentation of `SpecF`, `SpecG`, `SpecH`, `SpecJ`, the root module and the axiom check;
- the hand proof of the lower bound, and the passages on version 9 and on Theorem 1.5 in a draft of the README.

The files were read, not compiled (see "Limits" at the end).

References:

- "The note" is *Critical edges of Schrijver graphs*. Version 7 was a draft when this was written; I read its introduction and its Section 9.
- [KS17] is T. Kaiser, M. Stehlík, *Schrijver graphs and projective quadrangulations*, arXiv:1604.01582v1.
- [KS2] is T. Kaiser, M. Stehlík, *Edge-critical subgraphs of Schrijver graphs II: The general case*, arXiv:2007.09204v1.
- [MS19] is T. Müller, M. Stehlík, *Generalised Mycielski graphs and the Borsuk-Ulam theorem*, Electron. J. Combin. 26(4) (2019) #P4.8.

V(n,k) is the set of vertices of SG(n,k); (a;b) is a simplex with the black entries a and the white entries b.

## Verdict: SOUND WITH FIXES

The mathematics is correct. The five statements say what their documentation says, no hypothesis is hidden, and none is vacuous. I found no gap in the
hand proof, and the Lean files follow it. My own programs confirm the support, the boundary and the count of the chains, and the statements themselves
in small cases. All fixes concern documentation: a credit that is missing, one sentence that is not accurate, and numbers in the draft of the README.

Blocking: 0. Should fix: 4. Nits: 11.

## Findings

### Blocking

None.

### Should fix

**S1. The proof of the lower bound in [KS2] is not mentioned**
(`SGCrit/SpecK.lean:6-9`, `SGCrit/QGXG/Low/Bound.lean:16-18`, README draft, lines 26-28 and 536-538).

The texts say that the bound is proved here "by counting modulo 2, without topology", that Müller and Stehlík used Fan's lemma for generalised Mycielski
graphs, and that in [KS17] the bound for `QG(n,k)` is proved by topology. They do not say how [KS2] proves the bound for `XG(n,k)`: [KS2, Section 4] gives
a homomorphism from an iterated generalised Mycielski graph of K_2 to `XG(n,k)` and uses Stiebitz's theorem on these graphs, and it refers to [MS19] for
a discrete proof of that theorem from Fan's lemma. So [KS2] together with [MS19] also gives the bound without topology, and a reader of the present text
could think otherwise. The draft of version 7 of the note has the full credit.

Also, "used Fan's lemma in this way" (`Bound.lean:16-17`) is a statement about the details of the proof in [MS19], which I could not check, as I did not
have that paper. The wording of the note ("derived from a lemma of Fan") is enough.

Fix, for `Bound.lean:16-18` and README lines 536-538: "The bound is part of [KS2, Theorem 1.1]. In [KS2, Section 4] it is deduced from Stiebitz's theorem on
generalised Mycielski graphs, which T. Müller and M. Stehlík derived from Fan's lemma (*Generalised Mycielski graphs and the Borsuk–Ulam theorem*,
Electron. J. Combin. 26(4) (2019) #P4.8). The proof here is direct: Fan's counting argument is applied along the recursion of [KS17, Section 4]. In
[KS17] the lower bound for `QG(n,k)` is proved by topology." In `SpecK.lean` and in README line 27 one sentence with a pointer to this passage suffices, for
example: "In [KS2, Section 4] it is deduced from Stiebitz's theorem on generalised Mycielski graphs; see `SGCrit.QGXG.Low.Bound` for the credits."

**S2. "The complexes are those of [KS17]" is not accurate** (`SGCrit/QGXG/Low/Bound.lean:18`, README draft, line 538).

The recursion is the one of [KS17] (a collar over `QK(n-1,k)` and a smaller ball), but the collar is subdivided in another order, so a simplex of `H(n,k)`
need not be a face of the ball of [KS17]. Example, (n,k) = (8,2): `QK(7,2)` has the face with the black vertices {1,4}, {1,5}, {4,6} and the white vertex
{2,7}. The three black vertices are vertices of SG(6,2), so step (B2) of [KS17] clones them in the lexicographic order. Over this face the ball has the
faces with the black vertices {1,4}, {1,5}, {4,6}, {4,8} and {1,5}, {4,6}, {4,8}, {5,8}. The chain `H(8,2)` has the simplices with the black vertices
{1,4}, {1,5}, {4,6}, {5,8} and {1,4}, {4,6}, {4,8}, {5,8} instead (always with the white vertex {2,7}). The proof does not use that the complexes agree.

Fix: drop the sentence (as in S1), or: "The chains follow the recursion of the complexes of [KS17]; the collar is subdivided in another order, so their
simplices need not be faces of these complexes." The header of `Low/Rec.lean` ("this recursion is used for chains modulo 2") is accurate.

**S3. README draft: numbers of the previous version** (lines 17 and 274).

- Line 17 cites version 6 of the note. Version 9 of the library accompanies version 7, and Proposition 9.16 does not exist in version 6.
- Line 274 says "each of the 106 declarations". This is the count of version 8; `AxiomsCheck/SGCritAxioms.lean` now has 119 lines.

**S4. README draft and version 7 of the note** (lines 3-15, 19-23, 540-554, and all places with "Section 10").

The draft of version 7 that I saw adds more than Proposition 9.16: a Theorem 1.6, a Corollary 1.7 and a new Section 10 on an ordered version of Schrijver's
theorem. The remarks are Section 11 there. If version 7 keeps this form:

- lines 19-23 should name these additions, and the summary (lines 3-15) and the list "Not formalised" (lines 540-554) should say that Theorem 1.6,
  Corollary 1.7 and Section 10 are not formalized;
- "Section 10" in lines 7, 71, 223, 543 and 547 becomes Section 11, and "Conjecture 10.1" in line 548 becomes Conjecture 11.1;
- `SGCrit/SpecI.lean:23` and `:104` also say "Section 10" for the example in SG(12,4). If that file stays as it is, one sentence in the README can say
  that its documentation uses the numbering of version 6;
- `SGCrit.lean:91` could say in half a sentence what version 7 adds and that Section 10 is not formalized, as the root text does for earlier versions.

### Nits

**N1. Last identity** (`SGCrit/QGXG/Low/Verts.lean:14`). "The identities `al_al`, …, `be_g`": the last of the eight identities is `be_gw`. Fix: write
`be_gw`.

**N2. The chains for k = 0** (`SGCrit/QGXG/Low/Rec.lean:12-15`, `:138`). The definition of `H(n,k)` in the header has no range for k, and its second item
does not describe `H(1,0)`. The chains with k = 0 appear only in the code of `HF0`. Suggestion: "for `k ≥ 1`" in the second and third item, and "`H(0,0)` is
the single black vertex `∅`, `H(1,0)` the edge `(∅, ∅)`, and `H(n,0) = 0` for `n ≥ 2`".

**N3. Two names for g'** (`SGCrit/QGXG/Low/Verts.lean:28-30`). `gw m k P` is the same as `g' (m + 3) k P` of `SGCrit/QGXG/Rec.lean:62`. A lemma that says so (it
should hold by unfolding both definitions) would tie the chains to the recursion of Lemma 9.8.

**N4. Unused lemmas**: `Low.al_def` (`Verts.lean:32`) and `Low.HF_succ_zero` (`Rec.lean:156`) are not used. Fix: remove them, or
keep them on purpose.

**N5. The case n = 2k** (`SGCrit/QGXG/CritAll.lean:8`, README draft, line 97). Both name `Low.not_colorable` as the lower bound. That theorem has the hypothesis
`n ≥ 2k + 1`; the bound for all `n ≥ 2k` is `xg_not_colorable`, which treats n = 2k separately. Fix: name `xg_not_colorable`,
and `Low.not_colorable` for `n ≥ 2k + 1`.

**N6. "So"** (`SGCrit.lean:94`). The sentence derives the chromatic number and the critical edges from the lower bound alone. They also use the colourings
`xg_colorable` and `xg_colouring` (Proposition 9.13). Fix: "With `xg_colorable` and the colouring of Proposition 9.13 this gives …", as in the
README (lines 27-28).

**N7. Title** (`SGCrit/SpecK.lean:4`). "with no named input" does not hold for `stmt_thm15_all`. The list below the title is correct. Suggestion: add ", and
Theorem 1.5 with the recursion as its only named input".

**N8. `sg` and large colours** (`SGCrit/QGXG/Low/Sign.lean:315`). The description holds if all colours are smaller than `N`. Entries with other colours are ignored
by `Pr`. The header of the file has this condition, the documentation of `sg` does not. Fix: add "(for colours smaller than `N`)".

**N9. `Ai`** (`SGCrit/QGXG/Low/Rec.lean:199`). "The pairs of lists that occur in the chain" reads like a characterization. `HF_supp` proves one direction (every pair
that occurs has the property). Suggestion: "A property of the pairs of lists that occur in the chain".

**N10. A hypothesis that is not needed** (`SGCrit/SpecK.lean:29-31`). `1 ≤ k` is superfluous in `stmt_xg_critical_all`, as for k = 0 the graph has one vertex and no
edge. Keeping it is reasonable, because [KS2] assumes k ≥ 1.

**N11. Edge-critical** (`SGCrit/SpecK.lean:33-37`). [KS2] describes "edge-critical" in two ways: the removal of any edge decreases the chromatic number, and every
proper subgraph has a smaller chromatic number. The statement is the first form. The second one also needs that no vertex is isolated. This is
true, as A and A + 1 interlace. A lemma `∀ A, ∃ B, (XG n k).Adj A B` for `1 ≤ k`, `2k ≤ n` would give it at low cost.

## Answers to the questions

### 1. The statements

- **Reading.** `stmt_xg_chromatic`, `stmt_xg_critical_all`, `stmt_xgks_all`, `stmt_thm15_all` and `stmt_lab_all` say what their documentation says. The only
  hypotheses are the ranges of n and k and, in `stmt_thm15_all`, `KSRecEq EK EB`.
- **Subtraction.** `n - 2 * k + 2` is (n - 2k) + 2, and every statement with this number assumes `2 * k ≤ n` or `2 * k + 1 ≤ n`, so nothing is cut off.
  `stmt_xg_critical_all` has no such number; for n < 2k there is no pair of disjoint vertices, so no edge.
- **Boundary cases.** For n = 2k the graph is one edge and the statement says χ = 2. For k = 1 it is the complete graph K_n and the statement says χ = n,
  also for (n,k) = (2,1).
- **Not vacuous.** The graphs have edges for all n ≥ 2k ≥ 2, and `KSRecEq` is satisfied by `labK`, `labB` (`labK_rec`, `labK_recInv`).
- **[KS2, Theorem 1.1].** `stmt_xgks_all` is a faithful form of it. I compared `XGks` and `KS2.AlmostInter` with the text of [KS2, Sections 2 and 3]: the vertex set,
  the intervals [d,c], admissibility (both counts are c, and c, d lie outside A and B), switching by symmetric differences in the given order, alternation
  read from 1 to n, and the ranges of the c_i and d_i. The range k ≥ 1, n ≥ 2k is that of the theorem. For "edge-critical" see N11.
- **Named inputs.** `stmt_thm15_all` has the recursion as its only named input, and `stmt_lab_all` has none. That the label sets of the complexes of [KS17]
  satisfy `KSRecEq` is what the named input says; see also test 5 below.
- **Theorem 1.5.** The description in `SpecK.lean:14-16` is right. In the note the theorem says that `QG(n,k) = XG(n,k)`, that `QG(n,k)` is edge-critical, that its edges
  are the almost-interlacing pairs, and that `XG(n,k)` is a quadrangulation of RP^{n-2k}. `stmt_thm15_all` contains the first two and, by the definition of
  `XG`, the third one. The fourth is not formalized. The chromatic number in `stmt_thm15_all` is an addition (cf. [KS17, Theorem 1]).

### 2. The hand proof

I checked every step by hand and found no gap.

- **Chains and prisms.** Boundary and prism respect the rule that a simplex with two equal adjacent entries counts as 0, and dP(z) = z + (α;β)z for dz = 0.
- **Invariant (ii).** Let x be a black and y a white entry of a simplex of H(n-2,k-1), k ≥ 2. Then n lies in g'(x) iff x is not in V(n-3,k-1) and n-2 is not in x,
  iff {1,n-3} is contained in x, iff (by (ii) at level n-2) n-2 lies in y, iff {1,n-1} is contained in g_n(y). In this case the elements added to y+1 and x+1
  are 1 and n. Otherwise they are n, and 1 or n-1, and n-1 is not in y+1. So g_n(y) and g'(x) are disjoint, as claimed.
- **Identity (\*).** The exchange of the colours makes four relations necessary, and all four hold for x in V(n-2,k): α(α'x) = α(β'x) = cl(x,n) and
  β(α'x) = β(β'x) = cl(x,n-1). For n = 2k+2 the two extra simplices and their images under the exchange give (cl(E,n);cl(O,n-1)) and (cl(O,n);cl(E,n-1)), each
  twice. The smaller ball gives G(p;q) and G(q;p), as stated.
- **k = 1.** The only simplex from k - 1 = 0 is (∅;∅), which gives ({3};{2}) for n = 3. For n = 4 it and its image under the exchange are both mapped to
  ({4};{3}), and Z(1,0) = 0, so (\*) holds there too.
- **Sign count.** For a simplex in which black and white entries have different colours, the sum of f over its faces is f(a;b) + f(b;a) modulo 2. This holds
  for any number of entries, also for one: then the only face is the empty simplex, with f = 1. With n-2k+1 colours the entries of an alternating simplex of
  Z(n,k) are all black or all white, which contradicts r, s ≥ 1.

The proof of Proposition 9.16 in the draft of version 7 of the note is the same argument. I found no gap there either.

### 3. Hand proof and Lean files

They match, and the documentation of the definitions is accurate up to N1, N2, N8 and N9.

| Lean | hand proof |
|---|---|
| `HF0` | H(0,0) = (∅;), H(1,0) = (∅;∅), H(n,0) = 0 for n ≥ 2 |
| `HFs`, `HF k d F` | the three cases of H(2k+d,k); the sum of F over H(2k+d,k) |
| `PF m K F`, `GF m k F` | F at P(a;b), and F at G(p;q), for n = m + 3 |
| `al m`, `be m K`, `gw m k` | α, β and g' for n = m + 3 |
| `Ai (n-1) k` | r, s ≥ 1, r + s = n-2k+1, (i) and (ii) |
| `HF_supp`; `HF_bd`, `collar_image` | Section 3; Section 4 and the identity (\*) |
| `sg c N`, `sg_dd`, `sum_sg`, `sg_zero` | f, the counting step, f(Z(m,k)) = 1, the last step of Section 5 |

Two differences are only of form. The rule for equal adjacent entries becomes the hypothesis `Nd2 F`. The colours are 0, …, N-1 instead of 1, …, N, so a
full alternating simplex with `sg = 1` is black in Lean and white in the text.

### 4. Own tests

I wrote the programs from the definitions in the Lean files and from the texts of the hand proof, [KS2] and [KS17], and I did not look at the program that
belongs to the hand proof. All results are positive.

1. **Support (`Ai`) and boundary (`HF_bd`)** of H(2k+d,k), d = n - 2k. Full chains, with all degenerate simplices: k ≤ 3 with d ≤ 6, k = 4, 5 with d ≤ 5, and k = 6 with
   d ≤ 4. Without degenerate simplices: k = 1, 2 with d ≤ 8, k = 3 with d ≤ 7, k = 4 with d ≤ 6, and k = 5, 6, 7 with d ≤ 5 (n ≤ 19). Six broken versions of the recursion
   (β without its condition, β the identity, g' replaced by g_n or by g_{n-1}, no exchange of the colours in G, the white prism over the unmoved black entries) are
   all detected.
2. **Hand proof and Lean.** Chains written from the hand proof equal those written from the Lean files on 41 levels (k ≤ 6). The identity (\*) and the prism formula
   hold on 22 levels, with n = 2k+2 and k = 1 included.
3. **Signs.** On 60,000 random pairs of lists the matrix product equals the description of `sg`, and `sg_dd`, `sg_nd` and `sg_zero` hold.
4. **The count (`sum_sg`)** for 210 proper colourings (the colouring of `xg_colorable`, permutations of it, and random colourings with more colours): the sum is 1 at
   every level. Range: k = 1, 2 with n - 2k ≤ 5, k = 3, 4 with n - 2k ≤ 4, and (n,k) = (12,5), (13,5), (14,6). As a control, for 105 colourings with n - 2k + 1 colours,
   none of them proper, the sum at the top level is 0.
5. **The complexes of [KS17]**, built from the steps of its Section 4, for 21 pairs (n,k) with k ≤ 6 and n ≤ 15 (in step (B1) I took the vertices in the
   lexicographic order, too). The black-white edges of `QK(n,k)` are exactly the
   almost-interlacing pairs, and those of the ball are exactly the pairs in `H(n,k)`. `KSRec` and `KSRecInv` hold for them in 29 cases (k ≤ 7). In the tested
   cases the simplices agree for k = 1, for n = 2k + 2 and for (7,2). For (8,2) they do not, whatever order is used in
   step (B1): at least 12 of the 208 simplices of `H(8,2)` are not faces of the ball (S2).
6. **The statements.** By exhaustive search, χ(XG(n,k)) = n - 2k + 2 and every edge is critical for k = 1, n ≤ 6; k = 2, n ≤ 8; k = 3, n ≤ 9; k = 4, n ≤ 10; k = 5, n ≤ 12 (from
   n = 2k on). No vertex is isolated there. The search did not finish for (11,4) and (13,5).
7. **Definitions.** The definition of the note (`Basic.lean`) and that of [KS2] agree on all 8627 pairs of disjoint vertices with n ≤ 12. The graph of `labK` is `XG(n,k)`
   for 40 pairs (n,k).

### 5. Documentation

- The new pointers in `SpecF`, `SpecG`, `SpecH`, `SpecJ` and in the root module are correct. Every declaration and module named there and in the new files exists.
- Credits: see S1 and S2. The credit to Ky Fan (`Sign.lean:16`) is right: `sg_dd` is the counting step of his lemma. The bibliographic data of [MS19] agree
  with the bibliography of [KS2].
- No passage says or suggests that a published proof of other authors has errors or gaps, and no passage claims priority.
- README draft: apart from S1-S4 and N5 the passages on version 9 and on Theorem 1.5 are accurate. The Lean files of version 8 are indeed unchanged except for
  the files listed in lines 34-35, and the changes in `SpecF`, `SpecG`, `SpecH`, `SpecJ` are only in the documentation. The placeholders were not checked.

### 6. Other remarks

- I found no unused hypothesis in the new lemmas, and the recorded build has no warning about one. For the statements see N10. For unused lemmas and names see N3 and N4.
- The proof gives slightly more than the bound. For every proper colouring of `XG(n,k)`, n ≥ 2k + 1, with any number of colours, `sum_sg` and `HF_supp` give vertices
  a_1, …, a_r and b_1, …, b_s with r, s ≥ 1 and r + s = n - 2k + 1 such that all a_i b_j are edges, all colours are different, and the signs alternate. This could be
  stated as a short corollary. It is not needed.

## Limits

- I did not compile anything. That the new files compile without warnings, and the axioms that they use, I take from the record of the development build. The
  sources in that record differ from the files I read only by four line breaks in `Low/Bd.lean` and in documentation text.
- In that record the axiom check lists only `propext`, `Classical.choice` and `Quot.sound` for all 13 new lines. Three lines for older theorems of an unchanged file
  (`Fan.lemma51_critical_all`, `Fan.lemma61_critical_all`, `Fan.lemma62_critical_all`) gave "unknown constant" there. The three theorems are in the source, and the
  record of version 8 has the correct lines for them. The final build should show all 119 lines.
- I did not have [MS19] or Fan's paper. The credits were compared only with what [KS2] and the note say about them.
- The proofs of the earlier lemmas (9.1-9.7, the colouring of Proposition 9.13, the equality of Proposition 9.11) were reviewed before. Here I read only their
  statements and how they are used.

Files as read (first 16 digits of sha256): `SpecK` dcec817c42e0415f, `CritAll` 49a2298c4511c5fe, `Low/Cochain` 6ca76f432264f4b5, `Low/Sign` 1723408ef264a3ef,
`Low/Verts` f0514949bd49c689, `Low/Rec` 93c43f282deb4cd9, `Low/Bd` 3c905ec788365b05, `Low/Bound` 2d3f65fec3880c16, `SGCrit.lean` 8e164b302b596321,
`SGCritAxioms` 13744563678f3f21, `SpecF` d717df6164439e8f, `SpecG` 90cd29bce91ecb7c, `SpecH` e075fc5c8f28bf85, `SpecJ` 193887f147fd0766.

## Follow-up

All findings are resolved. I checked this after the changes; as before, I read the files and compiled nothing.

### What I checked

- **The changed texts:** the response to this report, `SpecI`, `SpecK`, `CritAll`, `Low/Rec`, `Low/Verts`, `Low/Sign`, `Low/Bound`, `SGCrit.lean`, and the new README, which I
  compared word by word with the README of version 8.
- **The code outside of comments.** The only changes are the new lemma `gw_eq` and the removal of `al_def` and `HF_succ_zero`. No definition, no statement and no other
  proof changed.
- **The record of a new build.** All changed files compiled without any output. The axiom check lists all 119 declarations, each with only `propext`,
  `Classical.choice` and `Quot.sound`. This also settles the three lines mentioned under "Limits". Since that build only line breaks in the documentation of `SGCrit.lean`
  have changed. `SpecF`, `SpecG`, `SpecH` and `SpecJ`, which differ from version 8 only in comments, were not part of it.
- **Numbers.** By program I compared all 605 references of the form "Lemma x.y" in the README and in the documentation of all Lean files with the numbering in the
  current draft of version 7 of the note. They match, apart from Lemma 3.5.1 of Matoušek's book and the sentence that says that Conjecture 10.1 is now Conjecture 11.1.
  The references to [KS17] and [KS2] are right, too. `SGCrit.lean:67` ("to Section 10") is about version 5 of the note and is right as it stands.
- **Test 5 again,** with a second version of the program that treats the interior boundary more carefully: if a contraction identifies two of its faces, they no
  longer belong to it. The complexes and all results are the same, and in every general step the interior boundary is the copy of `QK(n-3,k-1)` described in
  [KS17, Lemma 10].

### State of the findings

| finding | state | where |
|---|---|---|
| S1 | resolved | `Low/Bound.lean:16-22`, `SpecK.lean:9-10`, README lines 28-30 and 539-545 |
| S2 | resolved | `Low/Bound.lean:20-22`, README lines 543-545 |
| S3 | resolved | README lines 18 and 277 |
| S4 | resolved | README lines 7, 13-15, 23-25, 74, 226 and 550-556, `SpecI.lean:23` and `:105`, `SGCrit.lean:79` and `:91-92` |
| N1 | resolved | `Low/Verts.lean:14` |
| N2 | resolved | `Low/Rec.lean:12-18` |
| N3 | resolved | `gw_eq`, `Low/Verts.lean:32-33` |
| N4 | resolved | both lemmas are removed |
| N5 | resolved | `CritAll.lean:8-9`, README lines 100-101 |
| N6 | resolved | `SGCrit.lean:96-98` |
| N7 | resolved | `SpecK.lean:4`, `CritAll.lean:6` |
| N8 | resolved | `Low/Sign.lean:315-316` |
| N9 | resolved | `Low/Rec.lean:200` |
| N10 | no change needed | `1 ≤ k` is kept, as in [KS2] |
| N11 | resolved in the text | `SpecK.lean:10` says what "critical" means; the lemma was only a suggestion |

### The wording for S1

The statements about [KS2] agree with the text of [KS2, Section 4]. For [MS19] I rely on what its reader told me: Theorem 2.1 there is the version of Fan's lemma by
Prescott and Su, for symmetric triangulations aligned with hemispheres, and the proof of Corollary 3.1 uses the labels μ(v) = (-1)^{|λ(v)|} λ(v). Here a black entry x has the
sign (-1)^{c(x)} and a white one the opposite sign, which is the same change of signs. With this information the paragraph is accurate, and so are the words "uses the
same method". That the counting is carried out here for chains, and not quoted for a triangulation, is said by "direct" and by the sentence on `H(n,k)`.

### Final verdict: SOUND

Nothing remains to be fixed. One optional change of wording: in README lines 37-38, "(which now point to the new statements and use the new section numbers)" would be more
exact as "(which now point to the new statements or use the new section numbers)", because `SpecI` has only the new section number and the other four files have only the
pointers. The numbers were compared with a draft of version 7 of the note; if its numbering changes, they have to be compared again.

Files as read for this follow-up (first 16 digits of sha256): `SpecK` 633fd20bec884782, `SpecI` 4abe1daf90392260, `CritAll` 643f1304cb6ca50a, `SGCrit.lean` 688d0578291237b9,
`Low/Bound` 035a8fb020510b96, `Low/Rec` 48b2551fca170144, `Low/Sign` ffc79b33df01cb89, `Low/Verts` 844667a4887105d6, README 764d4fb50ba75310. Unchanged since the report:
`Low/Bd` 3c905ec788365b05, `Low/Cochain` 6ca76f432264f4b5, `SGCritAxioms` 13744563678f3f21, `SpecF` d717df6164439e8f, `SpecG` 90cd29bce91ecb7c, `SpecH` e075fc5c8f28bf85,
`SpecJ` 193887f147fd0766.
