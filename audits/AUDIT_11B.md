# Audit 11B: the case d = 9 of the results on interlacing edges

Date: 2026-12-26. This report continues the first one (*Audit of two results on critical edges of Schrijver graphs*). Reviewed: the new statements for d = 9, two new general files
(`SGCrit/Shape/Table.lean`, `SGCrit/Shape/Zero.lean`), the data and proofs for d = 9, and the changes that were made after the first report. File names are relative to the library.

- For every k ≥ 6, an edge of SG(2k+9,k) is critical if and only if it is interlacing (`stmt_from 9 6`, proved as `d9_critical`).
- An interlacing edge VW of SG(19,5) is critical if two elements of D = [n] \ (V ∪ W) are consecutive (`stmt_nineteen_five`, proved as `d9_five_critical`).

## Verdict: SOUND WITH FIXES

There is no blocking finding. The statements say what they are meant to say, I found no error in the proofs, and all my own computations agree with them. The only point to fix (S1) is
the part of S1 of the first report that was left open on purpose, until the numbering of the next version of the note is known.

I did not compile the library. The authors state that all files compile and that the axiom check lists only `propext`, `Classical.choice` and `Quot.sound`; this is not confirmed here.

## Findings

### Blocking

None.

### Should fix

**S1. (Open part of S1 of the first report.)** `SGCrit/SpecM.lean:14-15`, `SGCrit/SpecI.lean:19-20`, `SGCrit/D8Thm.lean:29`, `SGCrit/D8All.lean:5` and `:13` still cite "the first
sentence of Theorem 1.4 for `d = 8`". Theorem 1.4 of version 7 of the note is for d = 5, 6, 7. The paragraph in `SGCrit.lean` is now correct. Adapt the other places when the numbering of
the next version is known, or use the wording of `SGCrit.lean` now.

### Nits

- **N1.** `SGCrit/SpecM.lean:20`: "The other interlacing edges of `SG(19,5)` are the rotations of one edge." The sentence is true, but it is a remark that the library does not prove, and
  the statement file does not say that nothing is claimed about these edges. `SGCrit.lean:126-127` and `SGCrit/D9Thm.lean:18-19` say so. Add "(not proved in Lean); nothing is claimed about
  them".
- **N2.** `SGCrit/D9Thm.lean:13`, `SGCrit/D9/Cova.lean:3`, `Covb.lean:3`, `Covc.lean:3`, `CovSmall.lean:3`: the words "lie above certified words". They lie above a *rotated or reversed*
  certified word (`orient`). The files for d = 8 have the same wording.
- **N3.** `SGCrit/D9Thm.lean:15`: "For sum `18` Theorem 1.1 applies (`good_top`), and a larger sum forces an entry `≥ 3`". The first half holds only if all entries are at most 2, and the
  words with sum 14, 16 or 18 and an entry ≥ 3 are not mentioned. Suggested text: "A word with sum at least `14` and an entry `≥ 3` is reduced by the contraction lemma (`good_levels`). If all
  entries are at most `2`, the sum is at most `18`, and for sum `18` Theorem 1.1 applies (`good_top`)." `SGCrit/D8Thm.lean:12` has the same wording, with 16.
- **N4.** `SGCrit.lean:133`: "computes these numbers for the large graphs". The recursion is used for all eight graphs with d = 9, starting with SG(11,1). Write "for `d = 9`".
- **N5.** `SGCrit/D9/Covb.lean:3`: "second entry `1` to `2`" should be "second entry `1` or `2`".
- **N6.** `SGCrit/SpecM.lean:17`: `stmt_from 8 5` says the same as `stmt_thm14_all 8`. One sentence on this would help a reader who compares d = 8 with d = 9.
- **N7.** Six certificates are not named by any digit in the coverage files, so they are never used: the words (0,0,0,0,0,4,0,0,4) in `C4a`, (0,0,0,1,1,0,3,0,3) in `C4b`,
  (0,0,0,1,3,0,0,3,1) in `C4c`, (0,0,1,0,1,3,0,0,3) in `C4d`, and (0,0,1,0,3,0,3,0,1) and (0,0,1,1,0,0,3,0,3) in `C4e`. This is harmless. Leaving them out would change the positions of
  the words after them, so the digits would have to be computed again.

## Answers to the questions

**1. Statements.** By reading, and by test 7.
- `stmt_from d K` says: for every k ≥ K and every edge VW of SG(2k+d,k), the edge is critical if and only if V and W interlace. `stmt_from_colouring d K` is the "if" part as a colouring with
  d + 1 colours. For d = 9 and K = 6 this is the announced result.
- `stmt_nineteen_five` says: every interlacing edge VW of SG(19,5) for which `IsolatedD` fails is critical. `¬ IsolatedD` means that two elements of D are cyclically consecutive.
- Nothing is vacuous and nothing is hidden. SG(19,5) has 92378 interlacing edges, and 92359 of them have two consecutive elements of D.
- The sentence about the remaining edges is right. They are the 19 rotations of one edge. In the numbering 0, ..., 18 one of them joins {1,5,9,13,17} and {3,7,11,15,18}. Their words are the
  nine rotations of (1,1,1,1,1,1,1,1,2). The library claims nothing about them.

**2. `Table.lean`.** By reading, and by test 2. `cntC n k` is the number of entries of `cycSets n k`, that is, of vertices of SG(n,k) if n ≥ 3; this equation holds for all n and k. For
n ≥ 3 and every k, `tabC n k` is the table that `Star.lean` uses. The recursion follows the definition of `pathSets`: a list for length len + 2 is the list for length len + 1, followed by
the list for length len with the first position added to every set. In `incP` the number y of positions behind x is fixed, which is why the case y = l + 1 (x is the first position) gives the
number with all digits 1. The data modules use these equations before the kernel compares the stored numbers.

**3. `Zero.lean`.** By reading, and by tests 5 and 7. All six statements are right.
- `bit_succ` and `isolated_of_word`: if all entries are positive, every position outside V ∪ W is followed by one inside. The last position n - 1 is followed by the position 0, which lies in
  V ∪ W because the first entry is positive.
- `colorable_of_good_zero`: if two elements of D are consecutive, the word has an entry 0, for whatever rotation `word_of_edge` chooses.
- `good_of_zero`: a rotation moves the entry 0 to the front.
- `mem_wordsPos`: the positive words with d entries and sum s + d are the words with sum s with 1 added to every entry.
- `good_step`: yes, the contraction step from sum 12 to sum 10 keeps an entry 0. It changes one entry x ≥ 3 into x - 2 and leaves all other entries as they are, and x itself is not 0. The
  words without an entry 0 are not contracted at this step; they have their own certificates. This is needed, since for example (1,1,1,1,1,1,1,1,4) would lead to (1,1,1,1,1,1,1,1,2), which is
  not covered.

**4. Certificates.** All 1306 pass my own version of the Lean check and the direct check (tests 3 and 4).

**5. Coverage and the whole argument.** By reading, and by tests 5 and 6. The interlacing edges of SG(2k+9,k) are covered as follows.

| k | sum of the word | covered |
|---|---|---|
| 5 | 10 | the words with an entry 0, that is, 92359 of the 92378 interlacing edges of SG(19,5) |
| 6 | 12 | all: an entry 0 and an entry ≥ 3 (contraction to sum 10), entries at most 2 (certificates), positive entries (certificates) |
| 7 | 14 | all: an entry ≥ 3 (contraction to sum 12), entries at most 2 (certificates) |
| 8 | 16 | all, in the same way |
| 9 | 18 | all: an entry ≥ 3 (contraction to sum 16); otherwise the word is (2,2,2,2,2,2,2,2,2), whose edge has a regular end (Theorem 1.1) |
| ≥ 10 | ≥ 20 | all: there is always an entry ≥ 3 |

**6. Fixes and documentation.** The fixes for S2 and N1 to N8 of the first report are right. I undid the announced edits: the documentation, the renaming of `HasRun` and
`hasRun_of_large` to `HasArc` and `hasArc_of_large`, the new statements at the end of `SpecM.lean`, the new import, and the new lines of the axiom check. Then all ten changed files
agree byte for byte with the files of the first report (test 1). So nothing else was changed. The documentation of the new files is accurate apart from S1 and the nits. All numbers
in it agree with my counts, and every name that it mentions exists. I found no statement about errors or gaps in the work of others and no claim of priority.

**7. Anything else.** Every declaration of the new files is used, apart from the final theorems. The root module imports all modules of the library except the axiom check. The 18 new lines of
the axiom check name existing theorems and include the new final theorems.

## Own tests

All programs were written for this audit from the Lean definitions. The graphs were built directly, as the independent k-sets of C_n with disjointness as adjacency.

1. **Changes since the first report:** the comparison described in answer 6, for `SGCrit.lean`, the axiom check, `SpecM.lean`, the six older files in `SGCrit/Shape` and `SGCrit/D8/CovBase.lean`.
   The other 27 files of the first report have the same hashes as before.
2. **Tables:** the recursion of `Table.lean` for all n from 3 to 16 and all k from 0 to n + 2 (175 cases), and for the eight graphs SG(2k+9,k) with k = 1, ..., 8 (11, 65, 275, 935, 2717, 7007,
   16445 and 35750 vertices). It agrees with the numbers computed directly from the lists of vertices, and for the eight graphs also with the numbers stored in the files. The lists
   agree with my own lists of vertices, and their lengths with the formula n/(n-k) · C(n-k,k). *Control:* a changed recursion gives a wrong value at 12 of 13 positions.
3. **Certificates:** all 1306, namely 5, 8, 54, 334, 765, 105, 30 and 5 for k = 1, ..., 8. My version of the Lean check accepts all of them, with the tables stored in the files. A separate direct
   check confirms for each one that the ten classes cover all vertices, that all exceptions are vertices, and that {V,W} is the only disjoint pair inside a class. No failure. A colour
   has at most 236 exceptions.
4. **Controls for the certificates:** 10247 changed certificates from all eight levels (another centre; an exception removed, added or moved; two centres exchanged; another word; the word
   reversed; V removed from the exceptions). The two checks gave the same answer every time, so no wrong colouring was accepted. All certificates with another or the reversed word, or without V,
   were rejected.
5. **Coverage:** the digits in the files are right for all 19448 words with nine entries, sum 10 and first entry 0, for the 165 words with positive entries and sum 12, and for the 1554, 414 and 45
   words with entries at most 2 and sum 12, 14 and 16. My own search (subtract 2 from an entry ≥ 3, up to rotation and reversal) reaches a certified word from all 2493 classes with sum 10 and
   an entry 0, from all 7105 classes with sum 12, and from the 30 and 5 classes with entries at most 2 and sum 14 and 16. It does not reach one from (1,1,1,1,1,1,1,1,2) and
   (2,2,2,2,2,2,2,2,2), as expected. In all 218709 contraction steps from a word with sum 12 and an entry 0, an entry 0 remains. *Controls:* for 1294 of the 1306 certified words some
   word is no longer covered if this one is removed; 200 changed digits were all rejected.
6. **The whole argument:** for a word I built the colouring that the proof describes (certificate, rotation or reflection, contraction map) and checked it on every edge. It is proper for all 2493
   classes of interlacing edges of SG(19,5) with two consecutive elements of D, and for all 7105 classes of interlacing edges of SG(21,6). So both results are confirmed directly for
   k = 5 and k = 6, up to symmetry, as far as the colourings are concerned. It is also proper for random classes: 150 for SG(23,7), 40 for SG(25,8), 20 for SG(27,9) and 6 for SG(29,10). The colouring of Theorem 1.1 is proper for the
   word (2,2,2,2,2,2,2,2,2) in SG(27,9). *Control:* with a wrong deletion rule in the contraction map, 81 of 312 colourings are not proper.
7. **Statements and lemmas:** all 92378 sets D for SG(19,5), with the result given in answer 1. On all 4083 words with n ≤ 13 the word has an entry 0 exactly when two elements of D are
   consecutive, and this does not change under rotation (44979 cases). `mem_wordsPos` on 1715 words.
8. **Data modules:** in all 57 data modules for d = 8 and d = 9 the heading, the definitions and the theorems name the same graph, the same level and the right number of colours.

**Answered by reading only:** the correctness of the proofs in `Table.lean`, `Zero.lean`, `CovBase.lean`, `D9Thm.lean` and `D9All.lean`, and the absence of `sorry`, `native_decide`, new axioms and
similar constructs.

## Not checked

- Compilation, the kernel checks and the list of axioms. By reading, all finite checks for d = 9 use `decide +kernel`, which adds no axiom.
- How fast the kernel evaluates `cntC` and `tabC`, which the heading of `Table.lean` mentions.
- For k ≥ 7 test 6 is only a sample.
- Whether the 19 edges of SG(19,5) that are not covered are critical. The library does not claim anything about them.
- The parts of the library that the first report lists as not reviewed again (the proofs of the lower bound for χ(SG(n,k)) and of Theorem 20 of Simonyi and Tardos).

## Hashes (SHA-256) of the files as read

The hashes were the same at the beginning and at the end of the review. The list has the files that are new or changed since the first report. The other 27 files have the hashes given there.

```
5429295b541445873ed595a200b1d5959979bf7601f937fe3fd2e5179d7b6c29  SGCrit.lean
237ef5b144c98367adfcd0d4f5c6925f0ed5664b80936d536b382865caa167cf  AxiomsCheck/SGCritAxioms.lean
40b74d306fe9d43a2214e1f437549e05d42b7628322475f92e5195e2c73a4e42  SGCrit/SpecM.lean
e52ed6675100d948dcaf6aa2fba268b913b4bc61cd50420f37318fb1090fecaf  SGCrit/Shape/Cover.lean
fa455fcf72db6cc535bf6c06fc05b99c3e98dfb28d71db2b953371c57513acd0  SGCrit/Shape/LongCol.lean
7ed271d6b8d54f6b8e3c2bab4f892a10bc3d84fcda99814cab65c3f745402fe3  SGCrit/Shape/LongKey.lean
9d3011fd707f4566853fcdbdb1b7454827087f4144e9db7cc431131477b2c6f3  SGCrit/Shape/LongThm.lean
430e096bbd1dc54ab96a25e5601b4777699f9aa3770e3167714f0738855d494e  SGCrit/Shape/Star.lean
3ea150e881b4bba9027e98606ac87dc70035d1a4105ba7c4c8e9a1821b6ce4bc  SGCrit/Shape/Table.lean
7bf786da5bdcf1331b67722d69972eab75e4f5d0ca1fde2883b28dd4884aa532  SGCrit/Shape/Word.lean
8d518f23df0fe34d1d6d7977951106dad74609e92c118ac8a6f4f94974b9df2b  SGCrit/Shape/Zero.lean
0b997190f135c85a81d59b79e31b7cb74202b73dc41d435e10eafd9ce9c51951  SGCrit/D8/CovBase.lean
641d3fd9a090f6346bec74c02b3d8eb7e03825a39dc6d15fded998841580016e  SGCrit/D9/C1.lean
1c2dd8cfe7fa295ccd491d019a91b9b830b8835ce4c756217eddf8c47b38653d  SGCrit/D9/C2.lean
e829d381bb948f69b17e005939c633be6c48da1781ff18bf437531546bb06a8d  SGCrit/D9/C3.lean
7bb3c24fb799619018ecd3c2aec0b77da75554f00c5ac8c010c30adb3dfdf76a  SGCrit/D9/C4a.lean
0570112c47e3376f487ad2a5f7e2b8d07cae44b98d65e7ce6a16bb0b00b90fd7  SGCrit/D9/C4b.lean
179d2a24a4b9c52b56c68be247d8a49ae73619101ed149f9855165bcf56c03e0  SGCrit/D9/C4c.lean
a207e93906f7254d3250e648f63a50ce04a6a41b1e6f6e17bbcaa565fc18b6ff  SGCrit/D9/C4d.lean
1d7bb8d9f2d4910333feed3ba287c3da910525bced99e624c9fbf5461c729a8e  SGCrit/D9/C4e.lean
88da2e33dc8524f0bcaea916e6f45622408c3fdb3a848d364c9233863b380739  SGCrit/D9/C4f.lean
5ad38d6e6033a02b3df9a18306f9187825f43c61b759e97e9fd92c19033f20e0  SGCrit/D9/C5a.lean
ab8f142f308e4bb2e9f91bb3f5b41b4e5631df9b9440dda94941480a64f3b0dd  SGCrit/D9/C5b.lean
62f495f9a2dedd2dfe06db485aef18c9fc57bf98bda57a2554db3760f78427d9  SGCrit/D9/C5c.lean
40e989af96692b4e87ae5cfd1e7967d3e833b3d1eb7bf5afab58e6d858568983  SGCrit/D9/C5d.lean
baacbb6e61ab9d8bbf535b32d92740ad264af97ef5eb7ce32d96489fb05573f0  SGCrit/D9/C5e.lean
d1e3cc1d951b1085aa77b00088ec742eaac1a8fa1d271752d67085987231f6a5  SGCrit/D9/C5f.lean
9a41237f5f4d170b56ccec9d8521bea77fe340589492f3a457534487cc72088f  SGCrit/D9/C5g.lean
ced7fd971f5a972c27c5e98d7709e7df5293e7139a3074f8f9a9634b03f76640  SGCrit/D9/C5h.lean
bce4805f2a0c92cb575c79d991a197f6a096b9db1d9aceee179d5a83c0a750e6  SGCrit/D9/C5i.lean
0bbb88d1663315115201e8e2a6aded86ce74a2dc920f397566dcdd43d13ec0bf  SGCrit/D9/C5j.lean
9dfeac7a6ab721632380acf44b6fd9e35b3a479339f6c1bc29a2038d3af3a9e6  SGCrit/D9/C5k.lean
4dbaaaf5268085e473252d7b4a200450a450df85b41ccf13f96c49a192410f0c  SGCrit/D9/C5l.lean
8940307ba03227a4007041a434ba2575c8a649d1753a6ef299641efe8933ccb3  SGCrit/D9/C5m.lean
efb25fc191ac88d061cc12e51707e6b9959a382b93340524d781eaecc7a959db  SGCrit/D9/C5n.lean
6bf280b51114397b46a91a22944c125af1d6edc94eb4a7e619bb6b1d28d311fb  SGCrit/D9/C6a.lean
954ef44eb4fc5255492a6f36862555106a3bf6f1328c3e4d6a09b904ea8c4a81  SGCrit/D9/C6b.lean
6b8626365ead73262495b1f346deca3c768157fdd82e072d8c4ee43dcbdde362  SGCrit/D9/C6c.lean
1d7b91d3a6e6b82ce8298900023ac9ce8f76af0d94ed68599321b516000bb6ba  SGCrit/D9/C6d.lean
99b47cff3f1fe22ce2f528ace68981b591eb04c43ac886029e128d9394d59d3c  SGCrit/D9/C7a.lean
4d300f827278cd1a128398093e092106d27ed899cf94a334726195013338f1a1  SGCrit/D9/C7b.lean
23ec2a687692d00fb2d0b6e062798b1c6981a233ddd92ed434c62730d453bca5  SGCrit/D9/C8.lean
1ef3325f5331d39e0e1bd1b725fa2341d3fad35a898eb86ceb31d48def8f20dc  SGCrit/D9/CovBase.lean
06b88f28d7b29ec8a391e8274cfbedee4f06157709c00a5ba83cc38c8f6ed8f3  SGCrit/D9/CovSmall.lean
012b959fed0c51c40c118a4d262df9ca73f83d650d56e7a103131c45bb2a3502  SGCrit/D9/Cova.lean
b42c3981dbc84cd16da91e2d83c71197fe315591afbb6734baf1400baad65b03  SGCrit/D9/Covb.lean
ea2e57b4f7b88380e6d64628815a45e13e69108c82835fb73974da35f69c37ad  SGCrit/D9/Covc.lean
2eeccdb795f8b6c89568db240f4aed2df6833c7f8f586de0e24f76c90e1bcee3  SGCrit/D9/V1.lean
cd9bd7ef38b9924f02371e0532ad94e6c17d268df0fd34cb0ec14331ca677498  SGCrit/D9/V2.lean
252e11bc3363da87dbbcf9b2b2511264fa9abf51915cf500acfab6a55aa71492  SGCrit/D9/V3.lean
9906109f8181474e49a954cab0380f458fcd90bec1735293beff862ef31ce981  SGCrit/D9/V4.lean
456495206ea26b106849093f4ba37deef1a6e0564c91168a645b128280086904  SGCrit/D9/V5.lean
4461daf6f2ab9b12a6b1c5dbdaff5c41e6ecddc48cb4125e39b29f39f000cf16  SGCrit/D9/V6.lean
45cb70a06fee131fce6de2e157af4d8a53e72dfd02f28ff3a91d1b0ad4a5a3cd  SGCrit/D9/V7.lean
51f15880cde919842a8bb761db2df570c06c3ae6927a963ee217f7cc0801122d  SGCrit/D9/V8.lean
5d7afa47a545edf44bbc3d55a776b11c326f6f856c87fa8b0ce4479b0530b6cf  SGCrit/D9/Words.lean
8f041b2a39cb597cc1bd6a35da8139d5664a63959a99ebd67f9e471688aa95af  SGCrit/D9Thm.lean
24957645f60903ee2574b0068140f4b720b05480eb8fd84cb01f9f1a9887b257  SGCrit/D9All.lean
```
