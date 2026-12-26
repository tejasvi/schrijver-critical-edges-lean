# Audit 10A: an ordered version of Schrijver's theorem (Theorem 1.6 and Corollary 1.7)

Reviewed:

- the statements in `SGCrit/SpecL.lean`;
- their proofs in `Tucker.lean`, `Word.lean`, `Bound.lean` and `Ramsey.lean` of `SGCrit/Ordered/`;
- the definitions and lemmas that these files use: `SGCrit/SpecF.lean` (`Vtx`), `SGCrit/QGXG/Basic.lean` (`IsV`), `SGCrit/QGXG/Low/Cochain.lean`,
  `SGCrit/QGXG/Low/Sign.lean` and `SGCrit/Fan/Blocks.lean`;
- all changes against version 9: the root module `SGCrit.lean` and the axiom check;
- the passages on version 10 in a draft of the README.

The files were read, not compiled (see "Limits" at the end).

"The note" is *Critical edges of Schrijver graphs*, version 7 (`main.tex` with sha256 `7ab635352dc850623a422d7bd12ddbda52aa18ae72da4b58a41a49a01e045570`); I read
its introduction and its Section 10. There (3) is the form of the word of an edge `A → B` and (4) is the labelling of the sign vectors.

For a sign vector X, v(X) is the set of the first elements of its blocks 1, 3, …, 2k−1. X ≤ Y means that Y arises from X by replacing zeros by signs.

## Verdict: SOUND WITH FIXES

The mathematics is correct. The two statements say what Theorem 1.6 (first statement) and Corollary 1.7 say, for all allowed n, k and t; no hypothesis is hidden, and
neither statement is vacuous. `tucker` and `tucker_int` are correct forms of Tucker's lemma. The place where the Lean proof differs from the note (`isV_vs` instead of the
larger graph LP(n,k)) is right. My own programs confirm the definitions, the lemmas and the statements in small cases. The two fixes concern texts only: a number of the
previous version in the draft of the README, and a credit that is missing in the header of one file.

Blocking: 0. Should fix: 2. Nits: 13.

## Findings

### Blocking

None.

### Should fix

**S1. A number of the previous version** (README draft, line 300). "for each of the 119 declarations listed in `AxiomsCheck/SGCritAxioms.lean`": 119 is the number of
version 9. The file now lists 128 declarations; the new ones are `HT_bd`, `tucker`, `tucker_int`, `star`, `arrow_vs`, `isV_vs`, `lg_not_colorable`, `lg_chromatic` and
`cor17`. Fix: write 128.

**S2. No credit for the labelling in `Bound.lean`** (`SGCrit/Ordered/Bound.lean:8-12`). The header describes the labelling of the sign vectors by the first sign and by the
number of blocks or the colour of v(X), and names only "Section 10 of the note" as its source. The note says that the labelling (4) is similar to the one in F. Meunier's
proof of Schrijver's theorem, the README draft says the same (lines 586-587), and `SGCrit/Fan/Bound.lean` gives the full reference for the labelling used there. A reader who
sees only this file could take the labelling as new. Fix: add one sentence, for example: "The labelling is similar to the one in F. Meunier's proof of Schrijver's theorem
from Tucker's lemma (J. Combin. Theory Ser. A 118 (2011) 1820–1828; see also `SGCrit.Fan.Bound`); Section 10 of the note compares them."

### Nits

**N1. What is not formalized** (`SGCrit/SpecL.lean:18-19`; README draft, lines 138-139). `SpecL` says that "the other results of Section 10" are not formalized, but the
first statement of Lemma 10.4 is (`tucker_int`), and so is the case of Lemma 10.3 that the proof uses (`arrow_vs`). The list in brackets in the README lines 138-139 ("Fan's
part of Lemma 10.4, Remark 10.6 to Proposition 10.12") omits Lemmas 10.1 to 10.3 in the form of the note. The entry in "Not formalised" (lines 592-594) is exact. Fix: use its
wording in both places, for example "Lemmas 10.1 to 10.3 as stated in the note, Fan's part of Lemma 10.4, and Remark 10.6 to Proposition 10.12".

**N2. Prism and cone** (README draft, lines 572-574). "The sum over all maximal chains … on `m + 1` coordinates is built from the chains on `m` coordinates by a prism and a
cone (`HT`, `HT_bd`)": this gives only the chains with `+` at the last coordinate. The others come from them by changing all signs (second summand of `ZT`). The header of
`Tucker.lean` says it correctly.

**N3. A remark that is not in the list** (README draft, lines 592-594). After Corollary 1.7 the note says that the number t + 2k − 1 is best possible. This is not
formalized and not listed under "Not formalised". The unnumbered statements at the beginning of Section 10 (the form (3) of the word, the cases k ≤ 2 and n ≤ 2k + 1) could
be mentioned in the same entry.

**N4. The colour of v(X) if v(X) is not a vertex** (`SGCrit/Ordered/Bound.lean:8-12`). The header gives X the number `2k - 2 + c(v(X))`, where `c` is a colouring of LG(n,k),
and says a few lines later that v(X) need not be a vertex. In the proof (line 138) `c` is extended by 0. Say so in the header: "(with `c = 0` on sets that are not
vertices)".

**N5. Values without meaning** (`SGCrit/Ordered/Word.lean:105-106`, `:156-157`). If the word has fewer than j blocks, `fe w j` is the infimum of the empty set, that is, 0.
So `vs w k` is the set of the first elements of the blocks 1, 3, …, 2k−1 only if there are at least 2k−1 blocks. All theorems have this hypothesis; the two
documentation strings should mention it.

**N6. The header of `Tucker.lean`** (`SGCrit/Ordered/Tucker.lean:15-19`). (a) "Ky Fan's counting argument" has no reference here; `Sign.lean` has one (Ann. of Math. 56
(1952)). (b) "their boundary is the sum over the chains on `m` coordinates" holds modulo 2. (c) The description of `ZT m` as the sum over all maximal chains is correct (see
the answer to question 2), but it is not a theorem of the library, and the proof does not need it: it uses only `ZT 0 F = F []`, `ZT_add`, `ZT_zero`, `ZT_dl` and `HT_bd`. One
sentence about this would help a reader who looks for the proof.

**N7. References for Tucker's lemma in the README** (README draft, lines 133-134 and 572). The README names Tucker's lemma without a reference; `Tucker.lean` has "A. W. Tucker
1946; see Matoušek and Ziegler". Also, the README mentions in the part on version 8 (lines 523-524) a proof of Kneser's conjecture in Lean by J. P. Traverso Gianini "with an
octahedral Tucker lemma". That is the form of the lemma that version 10 adds, so the new passage should point to it, for example: "(for another proof of an octahedral Tucker
lemma in Lean see the work of J. P. Traverso Gianini cited above)".

**N8. Hypotheses that are not needed.** In `lt_last` (`SGCrit/Ordered/Word.lean:231`) the hypothesis `hk : 1 ≤ k` follows from `hb : b ∈ vs w' k`. `isV_vs`
(`SGCrit/Ordered/Bound.lean:113`) also holds for k = 0, and in both parts of the proof `1 ≤ k` follows from the membership that is to be refuted. Harmless.

**N9. Stronger forms at no cost** (suggestions). (a) `stmt_cor17` holds with `t + 2 * k - 1 ≤ S.card`, because `Arrow A B` depends only on A and B. (b) The sets A and B that
the proof finds come from vertices of SG(n,k): no two elements of A are neighbours in S, for k ≥ 2 the set A does not contain both the first and the last element of S, and the same
holds for B. (c) `lg_not_colorable` and `colorable_of_disjoint` give χ(G) = n − 2k + 2 for every graph G on the vertices of SG(n,k) that contains LG(n,k) and in which adjacent
vertices are disjoint; this contains Theorem 1.6 and the chromatic number of SG(n,k). (d) The remark of N3 is a short addition: colour a k-subset by the position of its
largest element, with one colour for all sets among the first 2k − 1 positions.

**N10. Names.** `star` (`SGCrit/Ordered/Word.lean:93`) says nothing about the statement. `cnt_mono`, `cnt_succ_le`, `fe_cnt` and `cnt_swap` use `cnt` for the number of blocks,
while `SGCrit.QGXG.cnt` is a different function; `wd` is also the name of a function in `SGCrit.Fan`. The documentation strings make all this clear.

**N11. A comment** (`SGCrit/Ordered/Word.lean:264`). "the numbers of blocks of `w'` up to `a`, `x`, `a'` and `b`": `x` is not introduced. It is `fe w (2 * i + 2)`, the first
element of the block of `w` that follows the block of `a`.

**N12. Names that are opened and not used**: `st_flip` and `one_le_st` in `SGCrit/Ordered/Word.lean:21`, `IsV` in `SGCrit/Ordered/Ramsey.lean:14`.

**N13. Wording** (`SGCrit.lean:104`; README draft, lines 30 and 34; `SGCrit/SpecL.lean:13`). "two results of Section 10": Theorem 1.6 and Corollary 1.7 are stated in Section 1;
the proof is in Section 10. In the short forms of Corollary 1.7 the condition k, t ≥ 1 is missing; the full statements have it.

## Answers to the questions

### 1. The statements

`Arrow A B` has three parts. (i) A and B are disjoint. (ii) Some element of A is smaller than all elements of B; for nonempty finite sets this is min A < min B. (iii) If
b < b' are in B and no element of A ∪ B lies strictly between them, then b is larger than all elements of A. This is, clause by clause, the definition in Section 10 of the note.
It agrees with the definition in Section 1 ("no two elements of B are neighbours before the last element of A"): if b < b' are neighbours in A ∪ B, then max A does not lie between
them, so max A < b or max A > b'. For empty sets `Arrow` has a value without meaning (`Arrow A ∅` holds for A ≠ ∅), but only sets with k ≥ 1 elements occur.

`LG n k` is the graph LG(n,k) of the note. Its vertices are the sets A with `IsV n k A`: A is a k-subset of {1, …, n} that contains no two consecutive integers and not both n and
1. For n ≥ 2 these are the k-subsets without cyclically consecutive elements. (For n = k = 1 the last condition excludes {1}; this case is outside n ≥ 2k.) Two vertices are
adjacent if A → B or B → A. As disjointness is a part of `Arrow`, the graph is a spanning subgraph of SG(n,k), and it has no loops.

`stmt_lg_chromatic` says: for all natural numbers n and k with k ≥ 1 and 2k ≤ n, the chromatic number of LG(n,k), as an element of ℕ ∪ {∞}, is n − 2k + 2. Because of 2k ≤ n the
subtraction is the usual one. This is the first statement of Theorem 1.6.

`stmt_cor17` says: for every linear order (in every universe), every finite set S with t + 2k − 1 elements, k, t ≥ 1, and every map c from the finite sets to a set with t elements,
there are disjoint k-subsets A and B of S with c(A) = c(B) and A → B. The subtraction is the usual one, since t ≥ 1. A colouring of the k-subsets of S extends to all finite sets
because t ≥ 1, so this is Corollary 1.7. (Disjointness is stated twice, once inside `Arrow`; this is harmless.)

Neither statement is vacuous: for n ≥ 2k ≥ 2 the set {1, 3, …, 2k−1} is a vertex, and there are linear orders with t + 2k − 1 elements for all k and t. There are no
hypotheses other than those named.

What is not formalized (the circular chromatic number for even n, and the other results of Section 10) is said in `SpecL`, in the root module and in the README draft; the exact list is
in "Not formalised". See N1 and N3 for the details.

### 2. Tucker's lemma

The pairs (P, N) of disjoint subsets of {1, …, n} that are not both empty (`Vec n`) are the nonzero sign vectors on n coordinates. The order on pairs is inclusion in both components,
and the exchange of the two sets is the change of all signs. With this, `tucker_int` is word for word the first statement of Lemma 10.4: the labels lie in {±1, …, ±m},
λ(−X) = −λ(X), and λ(X) ≠ −λ(Y) for X ≤ Y; the conclusion is n ≤ m. `tucker` is the same statement for the labels ±(κ(X) + 1) with κ(X) < N. Both are correct, also for n = 0.

*The sum over all maximal chains.* Let X_1 < ⋯ < X_{m+1} be a maximal chain of nonzero sign vectors on m + 1 coordinates, so X_i has i nonzero coordinates. Suppose that the last
coordinate has the sign + in X_{m+1}, and let X_p be the first member in which it is not 0. Let φ be the map "put + at the coordinate m + 1".

- If p = 1, then X_1 is the vector with the only nonzero coordinate m + 1, and the other members are φ(a_1), …, φ(a_m) for a maximal chain a on m coordinates. This is a term of the cone.
- If p ≥ 2, then X_p = φ(X_{p−1}), and leaving out the coordinate m + 1 in X_{p+1}, …, X_{m+1} gives a maximal chain a = (X_1, …, X_{p−1}, a_p, …, a_m) on m coordinates. The chain is the
  term a_1, …, a_{p−1}, φ(a_{p−1}), …, φ(a_m) of the prism over a.

In both cases a and p are determined by the chain, so each chain with + at the last coordinate occurs exactly once in `HT m (ZT m)`. The chains with − arise from these by changing all
signs, because the set of all maximal chains on m coordinates is invariant under this change. By induction `ZT m` is the sum over all 2^m · m! maximal chains, each taken once. So the
claim in the documentation is true.

*The boundary.* Modulo 2 the boundary of the prism over a chain l consists of l, of φ(l) and of the prism over the boundary of l. The boundary of the cone over φ(l) consists of φ(l) and
of the cone over the boundary of φ(l). In the sum over a system z of chains whose boundary is 0, the two terms φ(l) cancel and the terms with the boundary of l vanish, so z remains.
This is `HT_bd`, and its hypotheses (z is additive and vanishes on boundaries) are the right ones. Hence the boundary of `ZT (m+1)` is `ZT m` plus the same sum with all signs
changed, which is 0 (`ZT_dl`).

*The count.* The function f of the proof is 1 on a chain if the numbers κ of its members are different and the signs (−1)^κ·s, in the order of the numbers, are +, −, +, …. If one member
is left out, the sum of f over the results is f(l) + f(−l) (`sg_dd`); this needs that members with the same number have the same sign, which is the last hypothesis of
`tucker`. With the boundary formula the number of maximal chains on the first m coordinates with f = 1 is odd for every m ≤ n. For m = n such a chain has n different numbers smaller
than N. So n ≤ N. The proof is as described.

### 3. Comparison with the proof in the note

| Note | Lean files |
|---|---|
| Lemma 10.1 (max(A ∪ B) ∈ B if A → B) | not stated; `lt_last` gives it for the pairs that occur |
| Lemma 10.2 (LP(n,k) and LG(n,k)) | not stated; replaced by `isV_vs` |
| Lemma 10.3 | `arrow_vs`, for the first elements of the blocks |
| Lemma 10.4, first statement | `tucker_int`; the proof uses the form `tucker` |
| the labelling (4) | `fs`, `alt` and the function κ in `lg_not_colorable`; κ + 1 is the absolute value of the label |
| Lemma 10.5 | the four cases at the end of `lg_not_colorable` |
| the upper bound | `colorable_of_disjoint` |

`arrow_vs` follows the proof of Lemma 10.3. Let a < a' be neighbours in A ∪ B = v(X) ∪ v(Y), both in v(X), and suppose that some b ∈ v(Y) is not smaller than a. Then b > a'. The point x of
the note is the first element of the block of X after the one of a, and the point b' of the note, which lies between a and a', is the first element of the block of Y after the one of a.
The parity of the numbers of blocks of Y at a, x and a' replaces the statement in which blocks these points lie. All steps are right.

The argument for `isV_vs` is right as well. Let X ≤ Y have different first signs, each with at least 2k−1 blocks. By `star`, at every position from the first sign of X on, Y has at least one
block more than X.

- Let a be an element of v(X). Up to a, Y has at least two blocks, so the first element of v(Y), which is at least 1, is smaller than a. Hence 1 ∉ v(X).
- Let x be the largest element of v(X), the first element of the block 2k−1 of X. Up to x, Y has at least 2k blocks, so its blocks 1, 3, …, 2k−1 begin before x, and all elements of v(Y) are
  smaller than x ≤ n. Hence n ∉ v(Y).

Both sets have k elements and no two consecutive ones, because a block of the other sign lies between two of the blocks. So both are vertices of SG(n,k). In the proof of
`lg_not_colorable` the colours of v(X) and v(Y) are compared only for such pairs. The value 0 on sets that are not vertices is therefore not used in a comparison; it only has to be smaller
than n − 2k + 1, and it is. The other three cases are right: if X ≤ Y have different first signs, then alt(Y) ≥ alt(X) + 1, so the numbers differ if both vectors, or only X, have at most
2k−2 blocks, and it cannot happen that only Y has at most 2k−2 blocks. The numbers are at most n−2, so `tucker` gives n ≤ n−1, a contradiction. For k = 1 the first cases do not
occur, and the argument remains valid.

`colorable_of_disjoint` is right: two disjoint k-subsets of {1, …, 2k−1} do not exist, and two sets with the same largest element intersect. In `cor17` the increasing bijection from
{1, …, n} to S, n = t + 2k − 1, carries a colouring with t = n − 2k + 1 colours over to LG(n,k), and `Arrow.image` carries the edge back.

### 4. Own tests

The programs were written from the Lean definitions. All results agree with the files.

- *Definitions.* For all n ≤ 10 and k ≤ n/2 and all 13804 ordered pairs of disjoint k-subsets of {1, …, n}, `Arrow` agrees with the definition of Section 1, with that of Section 10 and with
  the form (3) of the word (2865 pairs satisfy A → B). `IsV` agrees with the independent k-sets of the cycle. For all 36 pairs (n,k) with n ≤ 12 the number of edges of
  `LG n k` is the number of Proposition 10.9 (for example 633 for (12,4)), and LG(n,k) = SG(n,k) exactly if k = 1 or n ≤ 2k + 1.
- *Theorem 1.6.* An exhaustive search shows that LG(n,k) has no proper colouring with n − 2k + 1 colours, and the colouring of `colorable_of_disjoint` is proper, for k = 1 and n ≤ 6, k = 2 and
  n ≤ 12, k = 3 and n ≤ 10, k = 4 and n ≤ 11, k = 5 and n ≤ 12, k = 6 and n ≤ 14, k = 7 and n ≤ 15 (31 pairs).
- *Corollary 1.7*, on sets of rational numbers: for (k,t) = (1,1), …, (1,4), (2,1), (2,2), (3,1), (4,1) for every single colouring, and by an exhaustive search for (1,5), (1,6), (2,3), (2,4),
  (2,5), (3,2), (3,3), (3,4), (4,2), (4,3) and (5,2). In the cases of the second list, with t + 2k − 2 elements there is a colouring with t colours in which disjoint sets have different colours.
- *`Word.lean` and `Bound.lean`.* For all pairs w ≤ w' of words of length at most 10 (9765625 pairs of length 10) and all k: `st`, `ps`, `fe` and `vs` describe the runs of equal signs, and `star`,
  `first_lt`, `lt_last` and `arrow_vs` hold (3383998 cases of `arrow_vs` for length 10). `isV_vs` holds for n ≤ 9 and all k (629940 cases for n = 9). For X = (+, −, 0, +) and k = 2 the set
  v(X) = {1, 4} is not a vertex of SG(4,2), as the header of `Bound.lean` says.
- *Sharpness.* For n ≤ 9 and all k the pairs (v(Y), v(X)), for X ≤ Y with different first signs and at least 2k−1 blocks each, are exactly the pairs of vertices with A → B. So the definition of the
  graph contains exactly the edges that the proof needs (cf. Remark 10.6 of the note).
- *`Tucker.lean`.* For m ≤ 6 the terms of `ZT m` are the 2^m · m! maximal chains, each once; `HT_bd` and `ZT_dl` hold for m ≤ 5. The function `sg` agrees with its description (9067 cases), and the
  counting step holds (1713 cases). For n = 2, 3, 4 an exhaustive search finds no labelling with n − 1 absolute values, and the label "first nonzero coordinate, with its sign" is a
  labelling with n. For random labellings that satisfy the hypotheses (n ≤ 4) the number of counted chains is odd for every m ≤ n.
- *The labelling of the lower bound.* For random proper colourings of LG(n,k), for 13 pairs with n ≤ 8, the labelling satisfies all hypotheses of `tucker`.

### 5. Documentation

It is accurate, apart from the points above. The references to Tucker, Matoušek and Ziegler in `Tucker.lean` agree with those of the note, the description "Ky Fan's counting argument" is
right, and the case k = 2 is credited to Barát, Gyárfás and Tóth with the numbers that the note gives. S2, N6 and N7 ask for three additions to the credits. In the new files, in the
root module and in the passages of the README on version 10 I found no sentence that says or suggests that a published proof of other authors contains an error or a gap, and no claim of
priority.

### 6. Other remarks

Hypotheses that are not needed: N8. In `stmt_cor17` the condition k ≥ 1 is needed (for k = 0 both sets would be empty). The condition t ≥ 1 is not needed for the truth of the statement,
since for t = 0 there is no map c, but it is natural. In `lg_not_colorable` both conditions are needed. Names: N10. Stronger statements: N9.

One more remark, not a request. The step `hone` in the proof of `tucker_aux` shows that the number of counted chains is odd. If the sign s(X) is replaced by (−1)^{κ(X)}·s(X), the hypotheses
remain true and the counted chains are exactly those in the second statement of Lemma 10.4. So Fan's part of the lemma, and with it Proposition 10.7 and the second statement of Theorem 1.6,
are within reach of the present files.

### 7. The README draft

I compared the passages on version 10 with the files and with the note.

- First paragraph: correct.
- "Version 10 of this record": correct, up to the wording in N13. I checked the sentence on unchanged files: compared with the Lean files of version 9, only the root module and the axiom check
  differ, and five files are new (`SpecL` and the four files in `SGCrit/Ordered/`). The library now has 233 Lean files.
- "Theorem 1.6 and Corollary 1.7 (version 10)": correct, up to N1 and N7. The names of the theorems and the descriptions of the statements agree with the files.
- "How the proof follows the note": correct, up to N2 and N7.
- "Not formalised", the entry on Section 10: correct and complete for the numbered results; see N3.
- "Review" and "Versions": correct.
- All numbers of theorems, lemmas, remarks and propositions of Section 10 agree with version 7 of the note.
- Outside these passages, the number of declarations in line 300 is that of version 9 (S1).

## Limits

- I did not compile the files. I was told that they compile without errors and warnings and that the axiom check reports only `propext`, `Classical.choice` and `Quot.sound`. I checked that
  the five new files contain no `sorry`, no axiom, no `native_decide`, no `set_option`, and no local notation or instance.
- `Cochain.lean`, `Sign.lean` and `Blocks.lean` are unchanged and were reviewed before. I read them and checked and tested the statements that are used here, but I did not go through
  every line of their proofs again.
- I did not have the papers of Barát, Gyárfás and Tóth, Tucker, Fan, Matoušek, Ziegler and Meunier. The references, and the numbers of the results in the first one, were compared with the note
  only.
- The placeholders in the README draft, the citation, the build and the final archive are not part of this review.

Files as read (first 16 digits of sha256): `SpecL` 520243225a365613, `Ordered/Tucker` f55e52f008a70a60, `Ordered/Word` e69cc3501fddfaa5, `Ordered/Bound` b282cf6bfe61f58a, `Ordered/Ramsey`
f1dc9d441831a8f9, `SGCrit.lean` 4f537a05177ff0a1, `SGCritAxioms` a6f93568d14e7fc6, `SpecF` d717df6164439e8f, `QGXG/Basic` 0a40a4d6ca40a55f, `Low/Cochain` 6ca76f432264f4b5, `Low/Sign`
ffc79b33df01cb89, `Fan/Blocks` 4ce75d3a57307bcd, README draft ae6555117e3bb909.

## Follow-up

The findings were answered, and the files were extended. Now the second statement of Theorem 1.6 (the circular chromatic number for even n), the second statement of Lemma 10.4 (Fan's lemma),
Proposition 10.7 and Corollary 10.8 are proved as well. This section is about the present state of `SpecL.lean`, of the seven files in `SGCrit/Ordered/` (`Fan.lean`, `Zigzag.lean` and `Circular.lean`
are new), of the root module and the axiom check, and of the passages on version 10 in the README draft. Again the files were read, not compiled. The text above is unchanged and describes the earlier
state; the lemma that is called `star` there is now `more_blocks`.

### Verdict: SOUND

All findings are settled. The new statements say what the note says, and the new proofs are right. There are five new findings, F1 to F5; all of them are nits.

### State of the findings

| Finding | State | Where |
|---|---|---|
| S1 | resolved | the number in the README draft (line 317) is now filled in from the axiom check; at present it is 137 |
| S2 | resolved | `Bound.lean:13-15` |
| N1 | resolved | `SpecL.lean:25-27`, `SGCrit.lean:114-115`, README draft, line 156 |
| N2 | resolved | README draft, lines 590-592 |
| N3 | resolved | README draft, lines 616-618 |
| N4 | resolved | `Bound.lean:8-9` |
| N5 | resolved | `Word.lean:105`, `:156` |
| N6 | resolved | `Tucker.lean:15-21` |
| N7 | resolved | README draft, lines 589-590 and 610-611 |
| N8 | resolved | `Word.lean:231`, `Bound.lean:119`; both lemmas are right without the hypothesis |
| N9 | not changed | these were suggestions; the statement of Corollary 1.7 follows the note |
| N10 | resolved | `star` is now `more_blocks`; the other names are explained in the documentation |
| N11 | resolved | `Word.lean:264-265` |
| N12 | resolved | `Word.lean:21`, `Ramsey.lean:14` |
| N13 | resolved | `SGCrit.lean:105-109`, README draft, lines 30-38, `SpecL.lean:18` |

### The new statements

*Circular chromatic number.* `IsCircular G r f` says that 0 ≤ f(v) < r for every vertex v and 1 ≤ |f(u) − f(v)| ≤ r − 1 for every edge uv. This is the condition in the definition of the note.
`stmt_lg_circular` says: for k ≥ 1, 2k ≤ n and even n, the number n − 2k + 2 is the least element of the set of all real numbers r for which such a map f exists. So n − 2k + 2 is possible, and no
smaller r is. This is the second statement of Theorem 1.6, and `stmt_thm16` consists of both statements.

*Proposition 10.7.* In `stmt_lg_zigzag` the colouring is any proper colouring with natural numbers; 0 is allowed, so the positive integers of the note are included. The vertices are w_0, …, w_{t−1}
with t = n − 2k + 2 instead of w_1, …, w_t. The shift does not change the parity of i − j, and i + j is odd exactly if i − j is. The values of w for other indices do not matter.

*Corollary 10.8 (1).* With t = n − 2k + 2, the number (n − 2k + 3)/2 in `stmt_lg_local`, rounded down, is (t + 1)/2, rounded down, that is, ⌈t/2⌉. The statement says that for every proper colouring
there is a vertex A such that A and its neighbours have at least ⌈t/2⌉ + 1 colours. As LG(n,k) is finite, colourings with natural numbers are enough. So the least ℓ for which some proper colouring has
at most ℓ colours in every closed neighbourhood is at least ⌈t/2⌉ + 1. This is the statement of the note.

*Fan's lemma.* `fan_int` has the hypotheses of `tucker_int`. It gives vectors Z_0, …, Z_{n−1} that are pairwise comparable, with |λ(Z_0)| < ⋯ < |λ(Z_{n−1})| and λ(Z_i) > 0 exactly for even i. The labels
are different, so the vectors are different, and in the order ≤ they form a chain X_1 < ⋯ < X_n. Its set of labels is {j_1, −j_2, …, (−1)^{n−1} j_n} with j_{i+1} = |λ(Z_i)|; the hypotheses give 1 ≤ j_1
and j_n ≤ m. This is the second statement of Lemma 10.4.

In all these statements 2k ≤ n, so the subtraction is the usual one. There are no other hypotheses, and none of the statements is vacuous.

### The new proofs

*`Pr_sorted`.* The product runs through the colours 0, …, N − 1 with a state 0 or 1, beginning with 0. Every entry changes the state, so before the entry with the index i the state is i mod 2. A black entry of
colour c has a nonzero factor only from the state 0 if c is even and only from the state 1 if c is odd, so c + i is even. For a white entry c + i is odd. Two entries of the same colour give the factor 0. This
is what the lemma says, and its induction on N is right.

*`fan`.* The count is applied to the sign s'(X) = (−1)^{κ(X)}·s(X). The hypotheses remain true, because κ(−X) = κ(X), and because comparable vectors with the same number have the same s and hence the same s'.
A black vector Z_i has s' = + and κ(Z_i) + i even, a white one has s' = − and κ(Z_i) + i odd. In both cases s(Z_i) = (−1)^i, as claimed.

*`lg_zigzag`.* The numbers of the labels are bounded because there are finitely many sign vectors. As the numbers increase, the number of Z_i is at least i. For i < t the index 2k − 2 + i is at most n − 1, and
the number of this vector is at least 2k − 2. Vectors with at most 2k − 2 blocks have numbers at most 2k − 3 (for k = 1 there are none). So the last t vectors have at least 2k − 1 blocks, and their numbers are
2k − 2 + c(v(Z)). Two of them whose indices have different parity are comparable and have different first signs, so `isV_vs` and `arrow_vs` apply. As t ≥ 2, every index has a partner of the other
parity, and hence all w_i are vertices. This replaces the use of Lemma 10.2 in the note.

*`lg_local`.* The indices 0, 2, …, 2(⌈t/2⌉ − 1) are smaller than t, the vertices with these indices are neighbours of w_1, and with w_1 they have ⌈t/2⌉ + 1 different colours.

*`lg_circular`.* The colouring with the colours 0, …, t − 1 shows that r = t is possible. Let f be a map for some r. If ⌊f(u)⌋ = ⌊f(v)⌋, then |f(u) − f(v)| < 1, so ⌊f⌋ is a proper colouring. For its vertices w_i we
have f(w_i) < ⌊f(w_i)⌋ + 1 ≤ ⌊f(w_{i+1})⌋ ≤ f(w_{i+1}), and w_i and w_{i+1} are adjacent, so the difference is at least 1. Hence f(w_{t−1}) − f(w_0) ≥ t − 1. As n is even, t − 1 is odd, so w_0 and w_{t−1} are adjacent and
this difference is at most r − 1. So r ≥ t. All steps are right.

The other changes (`ZT_sg`, `exists_counted`, `int_labels`, `lab`, `lab_swap`, `lab_ok`) divide the earlier proofs into parts; `lab_ok` is Lemma 10.5.

### Own tests

All results agree with the files.

- *Proposition 10.7 and Corollary 10.8 (1)*, by a complete search for the vertices w_i: for all proper colourings, up to the order type of the colours, of LG(n,1) with n ≤ 6 and of LG(n,k) for (n,k) = (4,2), (5,2), (6,2)
  (2124432 colourings), (6,3), (7,3), (8,4) and (9,4) (3543630 colourings); and for random proper colourings, also with gaps between the colours, for 13 pairs with 6 ≤ n ≤ 12.
- *The steps of the proof of `lg_zigzag` and `lg_local`*, for random colourings and all counted chains, for all 9 pairs (n,k) with n ≤ 6.
- *The circular chromatic number*, directly from the definition with real values: for each choice of the signs of f(u) − f(v) the conditions are a system of linear inequalities. The least r is 4 for LG(6,2) and
  LG(8,3), and it is n − 2k + 2 for (4,1), (6,1), (4,2) and (6,3). With the known description as the least fraction p/q with p ≤ |V| that belongs to a map into {0, …, p − 1}, it is 6 for LG(8,2), and
  n − 2k + 2 also for (2,1), (8,1) and (8,4). For odd n the same programs give 5/2 for LG(5,2) and 7/3 for LG(7,3), as in the note.
- *`Pr_sorted`* and its converse: all lists with at most 4 entries and at most 5 colours (11992 cases).
- *Fan's lemma*: for the random labellings described above (n ≤ 4), the number of chains as in the second statement of Lemma 10.4 is odd, so there is one.

### New findings

**F1 (nit). One more remark that is not formalized** (README draft, lines 616-619). After Corollary 10.8 the note says that the condition "n even" cannot be dropped: for k ≥ 2 the graph LG(2k+1,k) is a cycle with
circular chromatic number 2 + 1/k. As the second statement of Theorem 1.6 is now formalized, this remark should be named under "Not formalised".

**F2 (nit). The remark on the labels** (`Bound.lean:142-143`). "The absolute value of the label in the note is this number plus `1`" is true if the note's colouring is c + 1: the colours of the note are positive, those
of the function `c` begin with 0. Suggestion: add "for the colours `c + 1`".

**F3 (nit). Where Lemma 10.4 is stated** (README draft, lines 30-31 and 123). "statements in `SGCrit/SpecL.lean`" does not hold for the lemmas of Tucker and Fan, which are listed there too; `tucker_int` and
`fan_int` are stated in `Tucker.lean` and `Fan.lean`. Suggestion: say so in lines 38 and 144.

**F4 (nit). A name that is opened and not used**: `Vtx` in `Circular.lean:18`.

**F5 (nit). Two credits** (`Zigzag.lean:14-15`, `Circular.lean:9-13`, `SpecL.lean:33-34`; README draft, lines 152-154 and 605-606). (a) The note deduces the two parts of Corollary 10.8 from Proposition 10.7 "as in" the paper
of Simonyi and Tardos. The present texts credit the results for KG(n,k) and SG(n,k), but not this deduction. A clause such as "(the deduction is that of Simonyi and Tardos)" in the headers of the two files is
enough. (b) The texts name the authors who determined the circular chromatic number of KG(n,k) and SG(n,k) for even n. The note adds that for KG(n,k) the condition on n is not needed (P.-A. Chen, J. Combin. Theory
Ser. A 118 (2011) 1062–1071); this could be added.

### The texts

Apart from F1 to F5 the headers, the documentation strings, the last paragraph of the root module and the passages of the README on version 10 are accurate, and the numbers of the results agree with version 7 of the
note. The references to Fan (1952 and 1982), Meunier (2005 and 2011) and Simonyi and Tardos (2006) agree with those in the note; I did not have these papers. I found no sentence that says or suggests that a published proof of
other authors contains an error or a gap, and no claim of priority. Compared with version 9 only the root module and the axiom check are changed, and eight files are new; the library now has 236 Lean files.

### Limits

As above: the files were not compiled. I was told that they compile without any output of the compiler and that all 137 lines of the axiom check are within the three standard axioms. The new files contain no `sorry`, no
axiom, no `native_decide`, no `set_option`, and no local notation or instance.

Files as read for this follow-up (first 16 digits of sha256): `SpecL` 8b4a48bd620221c7, `Ordered/Tucker` 0efa5297d3546348, `Ordered/Fan` 97bbbb7f8e13c1b8, `Ordered/Word` 0c67892e678889d9, `Ordered/Bound`
41b920cf9ac6132a, `Ordered/Zigzag` cd3ca27488a6e0e7, `Ordered/Circular` d0e068580c344dad, `Ordered/Ramsey` 0019f7b367030762, `SGCrit.lean` 323fc615437d60e7, `SGCritAxioms` 0ca3b2ecbe3b32aa, README draft
765bf2e8aa6ba126. `SpecF`, `QGXG/Basic`, `Low/Cochain`, `Low/Sign`, `Fan/Blocks` and the note are unchanged since the report.
