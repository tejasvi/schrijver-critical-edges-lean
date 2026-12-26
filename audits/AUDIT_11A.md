# Audit 11A: the case d = 8, and interlacing edges with isolated elements of D

Date: 2026-12-26. Reviewed: the new and changed files of record version 11 (list with hashes at the end), compared with version 7 of the note *Critical edges of
Schrijver graphs*, Sections 2 to 8, and with the paper proof of the result for every d (Theorem A and its corollary). File names are relative to the library.

- Result 1 (`stmt_thm14_all 8`): for every k ≥ 5, an edge of SG(2k+8,k) is critical if and only if it is interlacing.
- Result 2 (`stmt_long`, `stmt_isolated`): Theorem A and its corollary, on interlacing edges VW for which no two elements of D = [n] \ (V ∪ W) are consecutive.

## Verdict: SOUND WITH FIXES

There is no blocking finding. The statements say what they are meant to say, I found no error in the proofs, and all my own computations agree with them. The two points to
fix (S1, S2) concern only the documentation.

I did not compile the library. The authors state that the files compile, that the kernel accepts the finite checks, and that only `propext`, `Classical.choice` and `Quot.sound`
are used; this is not confirmed here (see "Not checked").

## Findings

### Blocking

None.

### Should fix

**S1. The reference "Theorem 1.4 for d = 8" cannot be found in the note.** `SGCrit.lean:119-121`, `SGCrit/SpecM.lean:14-15`, `SGCrit/SpecI.lean:19-20`,
`SGCrit/D8Thm.lean:29`, `SGCrit/D8All.lean:5` and `:13`.
Theorem 1.4 of the note (version 7) is stated for d = 5, 6, 7 only, and its Section 11 says that the computation for d = 8 is not complete. The result for every d is not in
version 7 either. The paragraphs of `SGCrit.lean` on record versions 8, 9 and 10 name the version of the note that they accompany; the paragraph on record version 11 does not,
and it does not say that both results go beyond version 7.
Suggested text for `SGCrit.lean:119`: "Record version 11 adds two results on critical edges that are not in version 7 of the note, with no named input; [...] For every `k ≥ 5`,
an edge of `SG(2k+8,k)` is critical if and only if it is interlacing: this is the first sentence of Theorem 1.4, which the note states for `d = 5, 6, 7`, with `d = 8` [...]".
The other places can say "the statement of the first sentence of Theorem 1.4 (in the note for `d = 5, 6, 7`) with `d = 8`". If a later version of the note contains the two
results, name that version instead.

**S2. "Theorem A" is not defined.** `SGCrit/Shape/LongKey.lean:226` ("The key lemma of Theorem A") and `SGCrit/Shape/LongCol.lean:4` ("The colouring for Theorem A").
Neither the library nor the note has a Theorem A. Write "the key lemma for `stmt_long`" and "The colouring for `stmt_long`", or use the number that the result gets in the note.

### Nits

- **N1.** `SGCrit/SpecM.lean:17`: "They are proved in `SGCrit.Shape.LongThm` and `SGCrit.D8All`". The colouring part `stmt_thm14_colouring 8`, listed just before, is proved in
  `SGCrit.D8Thm`. Add that module.
- **N2.** `SGCrit/SpecM.lean:27-29`: the name `HasRun`. In Section 7 of the note a *run* is a maximal set of consecutive elements of D, and the corresponding sets in V ∪ W are
  *components*. `HasRun` is about V ∪ W. A name such as `HasArc`, or a remark in the documentation string, would avoid the confusion.
- **N3.** `SGCrit/Shape/Word.lean:8-11`: the relation to the note is not stated. The word is the shape (s;r) of Section 7 written as one sequence: the component size s_i, followed
  by r_i - 1 zeros. `good_of_below` (`Word.lean:378`) and `good_levels` (`SGCrit/Shape/Cover.lean:166`) are colouring forms of Corollaries 7.2 and 7.3 for words.
- **N4.** `SGCrit/Shape/Word.lean:123-127`: for a word with an odd sum `Good m a` holds trivially, since no k has 2k equal to the sum. All uses have an even sum. One sentence would
  help the reader.
- **N5.** `SGCrit/Shape/Star.lean:323`: `exOK` checks a little more than the documentation string says. If the exception `p` is one end of the deleted edge, the other end must also
  be an exception of the same colour. This can only reject more. In all 596 certificates exactly one colour has V and W as exceptions, always both.
- **N6.** `SGCrit/Shape/LongKey.lean:15`: "an independent set of `2k - 2` consecutive positions" should be "an independent set contained in `2k - 2` consecutive positions".
- **N7.** `SGCrit/Shape/LongKey.lean:89`: `Blocks` is described as "used in the proof of Lemma 3.1". Here it is used in the proof of `LEdge.key`; say "as in the proof of Lemma 3.1".
- **N8.** `SGCrit/D8/CovBase.lean:70`: "the 1 words with first entry `10`" should be "the word with first entry `10`".
- **N9.** `SGCrit/SpecM.lean:44` and `:50`: the hypothesis `1 ≤ d` is not needed. For d = 0 and k ≥ 1 the graph SG(2k,k) is a single edge, and `stmt_long` covers it. Keeping the
  hypothesis is fine if the statement should have the form of the paper.
- **N10.** `SGCrit/Shape/LongCol.lean` repeats `SGCrit/Special.lean` and `SGCrit/Colouring.lean` (about 400 lines) word for word, except for some documentation strings. A common
  structure without the field for regularity would avoid the repetition. This does not affect correctness.

## Answers to the questions

**1. Statements.** By reading, and by test 7.
- `IsolatedD V W` says that no two elements of D are cyclically consecutive. `HasRun t V W` says that t cyclically consecutive positions lie in V ∪ W. If D is not empty, this is
  the same as a component of C_n[V ∪ W] with at least t elements.
- With t = n - 2k + 2, `stmt_long` is Theorem A. The subtraction of natural numbers does no harm, because an edge of SG(n,k) exists only if 2k ≤ n (and k ≥ 1). `stmt_long` also
  includes the case d = 0, where it is true.
- `stmt_isolated` is the corollary. As d(d+1) is even, `d * (d + 1) < 2 * k` is the same as k > d(d+1)/2.
- `stmt_thm14_all 8` says: for every k with 8/2 < k, that is k ≥ 5, and every edge VW of SG(2k+8,k), the edge is critical if and only if V and W interlace.
- Nothing is hidden: the theorems have no further hypothesis. The statements are not vacuous. For n ≤ 14, 91 words satisfy both hypotheses of `stmt_long`; for d = 1, ..., 5 and the
  least k allowed in `stmt_isolated` there are 1, 7, 78, 1330 and 31465 words with isolated positions.

**2. Words.** By reading, and by tests 1 and 6. `Good m a` is the right notion: n and k are determined by the word, and it quantifies over all interlacing edges with this word. The
maps for rotation (`good_rot1`), reflection (`refl`, which fixes the position n - 1) and contraction (positions 0, 1, 2 in the first block, `relab` with x = 0) are correct. The
contraction needs k ≥ 2 and n ≥ 2k + 1, and both hold when the first entry is at least 3. For d ≥ 1 every pair of disjoint vertices, and so every interlacing edge of SG(2k+d,k), has
a word with d entries and sum 2k after a rotation (`word_of_edge`).

**3. Star certificates.** By reading, and by tests 2 and 3. The check is sound.
- `incid` and `table` are the incidence numbers. `hit t p` marks the vertices that meet p, and `inter u t p` those that contain p.
- `classBits` is the set of vertices that contain the centre and meet all exceptions, together with the vertices that contain an exception. So a vertex of the star and an exception
  always meet, and two vertices of the star share the centre.
- `exOK` compares every exception with all vertices that contain an exception. The only disjoint pair that it lets pass is {V, W}.
- `evm` and `odm` are the two ends by `side_of_word`, which uses that the edge is interlacing. Which of them is V is not known; `good_of_scert` treats both cases.
- The last condition of `scertOK` says that the classes cover all vertices. The vertex list is complete by `vertsComplete_cycSets`.

**4. Coverage.** By reading, and by tests 4 and 6. The levels fit together. The base is sum 10 (k = 5), with all 19448 words. A word with a larger even sum and an entry ≥ 3 comes
from a word with sum smaller by 2, still at least 10. A word with entries at most 2 has sum at most 16: the sums 12 and 14 are covered by certified words, and for sum 16 the only
word is (2,2,2,2,2,2,2,2), whose edge has a regular end, so that Theorem 1.1 applies. The certified words with sums 4, 6 and 8 are used only to reach words with sum 10.

**5. Every d.** By reading, and by test 5. The Lean proof follows the paper proof, with these differences.
- Step 1 of the paper (every vertex U meets the long component) is `meets_long`: U meets the positions 0, ..., d+1, because the other 2k - 2 positions contain at most k - 1 elements
  of an independent set.
- Step 2 (all elements of U ∩ D have the same type) is inside `key`.
- The left part of Steps 3 and 4 is `left_count`, with the same map c → c - 1.
- The right part uses `right_count`, taken over from the proof of Theorem 1.1. It counts the disjoint sets U, {c+1} and Z_e to the right of c inside V ∪ W. So the components and
  their sums (P2) are not needed.
- The Lean statement asks only that the positions 0, ..., d+1 lie in V ∪ W. The long component may begin before the position 0. The paper proof fixes P_0 = [1,t]; the Lean proof
  is a little more general here, and it is correct in this case too.
- For the corollary, `hasRun_of_large` applies the pigeonhole principle to the d entries of the word (zeros included). This is the argument of the paper.

**6. Own tests.** See the next section.

**7. Documentation.** Apart from S1, S2 and the nits it is accurate. The numbers in it (vertices per graph, words per first entry, 266 and 36 small words) agree with my counts, and
every name that it mentions exists. The two changed sentences, `SGCrit/SpecD.lean:22-23` and `SGCrit/SpecI.lean:19-20`, are correct about what is proved and where (for the second one see also
S1). I found no statement about errors or gaps in the work of others and no claim of priority.

**8. Anything else.**
- The proofs use every hypothesis of the new statements; only the one in N9 could be dropped. Every declaration of the new files is used, apart from the final theorems.
- `stmt_long` could be made stronger with a small change: the run of D just before the long component may have any length. The proof uses the neighbours only for elements of D up to
  the largest element c of U ∩ D, and c + 1 lies in V ∪ W if c is blocked. My test of this variant (256 words, n ≤ 19) had no failure. As a control I put a run of two elements just
  after the long component instead; then 97 of 133 cases fail. The variant is optional, and I did not prove it.
- One of the 596 certificates is not needed for the coverage: the one for the word (0,0,1,0,3,0,1,3) in `SGCrit/D8/C4a.lean`.

## Own tests

All programs were written for this audit from the Lean definitions. The graphs were built directly, as the independent k-sets of C_n with disjointness as adjacency.

1. **Words against edges**, all SG(n,k) with 3 ≤ n ≤ 14 and d ≥ 1: 46395 pairs of disjoint vertices, among them 16362 interlacing edges (C(n,d) for each n and k), in all 303065
   admissible rotations. The word always has d entries, sum 2k and the right positions; for interlacing edges the ends are the sets of even and odd rank. Conversely each of the 8178
   words gives an interlacing edge with this word. Reflection reverses the word. No failure. *Control:* in all 196673 cases with a pair that is not interlacing, the ends differ from
   the sets of even and odd rank.
2. **Certificates:** all 596, namely 12, 45, 149, 361, 24 and 5 for SG(12,2), SG(14,3), SG(16,4), SG(18,5), SG(20,6) and SG(22,7). My version of the Lean check accepts all of
   them. A separate direct check confirms for each one that the nine classes cover all vertices and that {V,W} is the only disjoint pair inside a class. The tables and vertex
   numbers in the files agree with mine. No failure.
3. **Controls for the certificates:** 20909 changed certificates for the graphs with n ≤ 18 (another centre; an exception removed, added or moved; two centres exchanged; another
   word; the word reversed; W removed from the exceptions). The Lean check and the direct check gave the same answer every time, so no wrong colouring was accepted. All
   certificates with an exception removed, with another or the reversed word, or without W were rejected. Of the 2700 with one changed centre, all but one were rejected, and
   that one is still a proper colouring.
4. **Coverage:** all 19448 words with eight entries and sum 10, and all 266 and 36 words with entries at most 2 and sum 12 and 14. Both the digits in the files and my own search
   (subtract 2 from an entry ≥ 3, up to rotation and reversal) reach a certified word every time (1282, 24 and 5 classes up to symmetry). *Controls:* after removing one certified
   word, for 595 of the 596 choices some word is no longer covered; 300 changed digits were all rejected.
5. **Theorem A:** the colouring of `LongCol.lean`, computed from the definitions `IsZe`, `Blocked` and `colour`, for all words that satisfy the hypotheses of `stmt_long` with
   n ≤ 24, and for every admissible choice of the position 0: 1672 words, 6372 cases; also d = 8, n = 26: 8 words, 9 cases. In every case the key lemma holds, and the colouring is
   proper and has at most d + 1 colours. In 4344 of the cases the long component begins before the position 0. *Controls:* with isolated positions but no component with d + 2
   elements, 154 of 1066 cases fail (n ≤ 20). With one pair of consecutive elements of D and a long component, 74 of 278 cases fail (n ≤ 16).
6. **The whole argument for d = 8:** for a word I built the colouring that the proof describes (certificate, rotation or reflection, contraction map) and checked it on every
   edge. The colourings for all 1282 classes with sum 10 are proper. So all interlacing edges of SG(18,5) are confirmed directly, up to symmetry. The colourings for random
   classes with sum 12 (400 classes), 14 (200) and 16 (40) are proper as well, and so is the colouring of Theorem 1.1 for (2,2,2,2,2,2,2,2) in SG(24,8). *Control:* with a wrong
   deletion rule in the contraction map, 42 of 161 colourings are not proper.
7. **Hypotheses:** on the 8178 words of test 1, `IsolatedD` holds exactly when all entries are positive, and `HasRun t` exactly when some entry is at least t (0 ≤ t ≤ n + 2).
8. **Definitions of "critical" and "interlacing":** exact colouring search on SG(n,k) for (n,k) = (3,1), (5,1), (5,2), (6,2), (7,2), (7,3), (8,3), (9,3), (9,4), (10,4): an edge is
   critical exactly when it is interlacing, for all edges up to symmetry. In SG(8,2) and SG(9,2), where k = ⌊d/2⌋, some interlacing edges are not critical, as expected. For
   SG(10,3) 17 of 30 classes agree, and the search was stopped before it decided the other 13.

**Answered by reading only:** the line-by-line correctness of the proofs in the new files, the absence of `sorry`, `native_decide`, new axioms and similar constructs, and that the two
changed statement files differ from the previous version only in the two documentation sentences.

## Not checked

- Compilation, the kernel checks and the list of axioms. I compiled nothing. By reading, the finite checks all use `decide +kernel`, which adds no axiom.
- The unchanged part of the library. I compared it with the previous version (it is identical) and read the parts that the new files use directly, including the contraction
  lemma and the key lemma of Theorem 1.1. I did not review the proofs of the lower bound for χ(SG(n,k)) and of Theorem 20 of Simonyi and Tardos again. The first is used for
  criticality in both results, the second for the "only if" part of result 1.
- Test 6 is complete only for sum 10; for larger sums it is a sample. Test 5 is complete only up to n = 24.
- New files for d = 9 and a new module `SGCrit/Shape/Table.lean` appeared in the library while I was reading. They are not part of this review, and no reviewed file imports
  them. If the release is to contain only reviewed files, leave them out.

## Hashes (SHA-256) of the files as read

The hashes were the same at the beginning and at the end of the review.

```
de14d580c16215a23bb80cc0f0d0e0deb8370b631bbb1ad49c034bb34ec80f07  SGCrit.lean
e0d4edae83faa5957920c1434f886a9775349aa93a60bf2e488047bb219e5fa7  AxiomsCheck/SGCritAxioms.lean
96901f8f031bb24418a40779d7c5d387d39b9939aa366022c965faab61a779a5  SGCrit/SpecM.lean
bd5656fee6dc3b1969a0a39d2c95347762b6d6c180461bbedcd8eb2d925267a6  SGCrit/Shape/Cover.lean
9d55e92da981b585f2abf979c122a1a5505445214611bebd62a928480f968130  SGCrit/Shape/LongCol.lean
de0949795667e1ebb4adf0fc824c1d11cc71b6ff5e032c97440be6a8a87be593  SGCrit/Shape/LongKey.lean
d7ac272a4f82373e7b8a92096182259265d718c0c5ac85bd82d3da1c272da491  SGCrit/Shape/LongThm.lean
e25773424f5b505bb5565cb5a1a8caea7bf3fd07157de15297071c15ca524979  SGCrit/Shape/Star.lean
feaa5b4977e61baf1f37bebce930f9fbcb29607e326637e3dab1664f1843b5bb  SGCrit/Shape/Word.lean
a2f79d91465d95ee379208a567d86429167f79f2f682339a918f8c0b677c1df6  SGCrit/D8/C2.lean
4804deaa778990c7306c4702e5dd147580a4d28f81f43456d8fc61beae82e485  SGCrit/D8/C3.lean
4e42292e169b830bc9051b686aeb49e81ee5a4438e21a83efe8eb0a24e1815eb  SGCrit/D8/C4a.lean
a285f18a1104abba5ba00a6cd704cfeb4b59bcfe0abaa488c440cc2e02079fa3  SGCrit/D8/C4b.lean
442f762f1386944dacd7c3a72ae624fb2ee9b276a07636fb6abba85339644615  SGCrit/D8/C4c.lean
9c133e947da6edc4774c3a9a2d80cc1efebe0fc59a0c156fad134abb368fb43a  SGCrit/D8/C5a.lean
eb14f89030718eef45b00d17b6bd8f7b32b9b5af48ca6b780f923e4d8f5b3936  SGCrit/D8/C5b.lean
22c663c695615523b3bf2880158bd46c566e5487978445de931a562cf344e1e5  SGCrit/D8/C5c.lean
9353f58ce57515aeeee1f5d83eca1e2d44b3d70bbfd9d092072a0c781314ae10  SGCrit/D8/C5d.lean
0966792599cdb2be2b6290069fe4b8f7743d36ad66199685877a7a35ab557468  SGCrit/D8/C5e.lean
821470e1449722eb4dd9736de0e37da9b207f0989caa5738590d9db2ba7ba962  SGCrit/D8/C5f.lean
707e6673fd0294d4688075e824307dba853511e19df72bd3fa9ed31ac8724750  SGCrit/D8/C6.lean
75571996973ca18c06c0c1c67b82e17b9c535591e4a3d07be8e62440a7b71625  SGCrit/D8/C7.lean
64bdc65e7ad0f71d196e5caa1fc4171b099de191316dd528f863158d534cf64c  SGCrit/D8/CovBase.lean
511d3b8c85615a5db5c4ad2968198f6e2166384b5cbbb22ded3243b11f617f38  SGCrit/D8/CovSmall.lean
b3c11164bca6a5c8f34f68d2141a02f865dc3ff007e2d57c89a325cc65e98beb  SGCrit/D8/V2.lean
7b85476939f0463e2e1421bf9834ce5d6f2179274895116b1461dc6f69f0e799  SGCrit/D8/V3.lean
2515166348a192dfcef6f148d49ea31342304b8ee721398402e8bbac27d33147  SGCrit/D8/V4.lean
23c39919a2cf2a4d6375457b77b1397247c3df662266eb353658c313ade4826d  SGCrit/D8/V5.lean
7afbb13358ec7a4864ddf4d433511e57a3b70c39481fd789abf550e577c75944  SGCrit/D8/V6.lean
9e3bc8f38351226b8852012745cbadd339f09234b8f4f5febbcb394c7fcb1888  SGCrit/D8/V7.lean
655cd80782266fa834479c2c694d7de32828dfd7c038f6f46d0aadd3b7f54ae5  SGCrit/D8/Words.lean
a9e7827d54b01e882d92cd114b45325f37d6581f01f22e5238e695c431317a37  SGCrit/D8Thm.lean
e8b36a330d84a8b8088639f37a76db21adf415bf7791f0902a3359cf82021abd  SGCrit/D8All.lean
3f853ffe87b4490240aea9cc58883b90022497421e788c950af8cfeb71c27bad  SGCrit/SpecD.lean
9fb2b742de13e0d0509e3801a218f799a48e31630b1bad8b67e203eac7e9d41d  SGCrit/SpecI.lean
ff95dab9ba60dcfad1a263599a4efac3c0843c873a8d57f5156a9c959e383ce4  lakefile.toml
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  lean-toolchain
4e22592beccb0ae9af5787448f978bf6e985e7ee3ff6a7cc9263614513618bff  paper proof of Theorem A
7ab635352dc850623a422d7bd12ddbda52aa18ae72da4b58a41a49a01e045570  source of the note, version 7
```
