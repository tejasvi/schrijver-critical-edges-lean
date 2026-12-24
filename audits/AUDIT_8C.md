# Audit 8C: `XG(n,k)` without an edge has a proper colouring with `n - 2k + 1` colours

Reviewed:

- the statements in `SGCrit/SpecJ.lean`;
- their proofs in `SGCrit/QGXG/CoreDown.lean`, `SGCrit/QGXG/Col.lean`, `SGCrit/QGXG/ColInd.lean` and `SGCrit/QGXG/Crit.lean`;
- the changed hypothesis of `clone_inv` in `SGCrit/QGXG/Conv.lean`;
- the definitions that these files use;
- the hand proof, an induction on n.

The files were read, not compiled (see "Limits" at the end).

References:

- "The note" is *Critical edges of Schrijver graphs*, version 5.
- [KS2] is T. Kaiser, M. Stehlík, *Edge-critical subgraphs of Schrijver graphs II: The general case*, arXiv:2007.09204v1.
- [KS17] is T. Kaiser, M. Stehlík, *Schrijver graphs and projective quadrangulations*, arXiv:1604.01582v1.

V(n,k) is the set of vertices of SG(n,k), and "edge" means edge of XG(n,k), that is, almost-interlacing pair.

## Verdict: SOUND WITH FIXES

The mathematics is correct. The four statements have no hidden hypothesis and are not vacuous. Every step of the hand proof is justified, and the Lean
proof follows it. The two fixes concern the root module with the axiom check, and one sentence of documentation that claims too much.

Blocking: 0. Should fix: 2. Nits: 9.

## Findings

### Blocking

None.

### Should fix

**S1. The new modules are not yet part of the library, and the root text is out of date**
(`SGCrit.lean:1-14`, `SGCrit.lean:84-86`, `AxiomsCheck/SGCritAxioms.lean:85`).

- Only the development file imports `SGCrit.QGXG.Crit`. The root module does not, so the default build would not compile the new files.
- The axiom check has no line for the new theorems.
- The root text says "That every edge of `QG(n,k)` is critical still uses [KS2, Theorem 1.1] (`SGCrit.QGXG.critical_rec`)". This is no longer true:
  besides `KSRecEq`, `qg_critical_rec` needs only the lower bound for the chromatic number.

Fix: import `SGCrit.QGXG.Crit` in the root module. Add `#print axioms` lines for `core_down`, `exists_col`, `xg_colouring`, `xgks_colouring`,
`xg_critical` and `qg_critical_rec`. Replace the sentence, for example by: "`SGCrit.SpecJ` states, and `SGCrit.QGXG.Crit` proves, that `XG(n,k)` without
an edge has a proper colouring with `n - 2k + 1` colours (no named input), and that every edge of `QG(n,k)` is critical, with `KSRecEq` and the lower
bound `χ(QG(n,k)) ≥ n - 2k + 2` ([KS17, Theorem 1]) as named inputs."

**S2. "The second part of Theorem 1.5" claims too much** (`SGCrit/SpecJ.lean:14-15`, `SGCrit/QGXG/Crit.lean:41`).

The second sentence of Theorem 1.5 of the note makes three claims: `QG(n,k)` is edge-critical, adjacency in `QG(n,k)` means almost-interlacing, and
`XG(n,k)` is a quadrangulation of `RP^{n-2k}`. `stmt_qg_critical_rec` is only the first claim, and the third is not formalized.
`SGCrit/SpecH.lean:19-20` has the correct wording ("part of the second sentence of Theorem 1.5").

Fix: use that wording in both places, and repeat in `SpecJ.lean` that the quadrangulation statement is not formalized.

### Nits

**N1. Titles without the hypothesis** (`SGCrit/SpecJ.lean:4`, `SGCrit/QGXG/Crit.lean:6`). Both titles say that the edges of `XG(n,k)` are critical. This is
proved under the hypothesis `χ(XG(n,k)) ≥ n - 2k + 2`. `SpecJ.lean` says so in its first paragraph; the header of `Crit.lean` does not. Suggestion: "The
edges of `XG(n,k)` are critical, given the lower bound for the chromatic number".

**N2. Credit for the map X ↦ core(X) - 1** (`SGCrit/QGXG/CoreDown.lean:4`, `:12-13`, `:269`). This is the map f of [KS17, Section 3], which is shown there
to send disjoint sets to disjoint sets. The note credits it in its introduction. Suggestion: add the reference. What `core_down` adds is that the map sends
edges of XG(n,k) to edges of XG(n-2,k-1).

**N3. Wording of the labels** (`SGCrit/QGXG/ColInd.lean:10-11`). The text says that the exceptional sets "are labelled by their element `xt X` outside the
core". This is not literally so: `core(A) ∪ {1}` gets n-1 in the first case. In the second case `core(B) ∪ {1}` gets n-2 and `core(A) ∪ {n-2}` gets n-1. The
list below the sentence is correct. Suggestion: "their label depends on the element `xt X` outside the core".

**N4. Two small corrections of text** (`SGCrit/QGXG/ColInd.lean:7-8`, `SGCrit/QGXG/Col.lean:6`). "every edge `AB` of `XG(n,k)` has a proper colouring of
`XG(n,k) - AB`" should read "for every edge `AB` of `XG(n,k)` there is a proper colouring of `XG(n,k) - AB`". In `Col.lean` the theorem `exists_col` is
cited without its module; it is in `SGCrit.QGXG.ColInd`.

**N5. A version of `stmt_xg_critical` for the graph of [KS2] is missing** (`SGCrit/SpecJ.lean:31-34`). The colouring is stated for both `XG` and `XGks`, but
criticality only for `XG`. The version for `XGks` follows at once from `xg_eq`. It would say literally that, for given n and k, the first sentence of
[KS2, Theorem 1.1] implies the second. The docstring could also say that the hypothesis is the first part of [KS2, Theorem 1.1].

**N6. The hypothesis `1 ≤ k` is not needed** (`SGCrit/SpecJ.lean:25`, `:29`, `:33`, `:39`). For k = 0 the graphs have one vertex and no edge, so the
statements hold trivially. The hypothesis is harmless and matches the papers; no change is required.

**N7. Redundant hypotheses in lemmas** (`SGCrit/QGXG/Conv.lean:36`, `:72`; `SGCrit/QGXG/CoreDown.lean:20`, `:259`).

- In `clone_inv` and `core_move`, both `1 ≤ k` and `2k ≤ m` follow from the other hypotheses: the first set contains m+1, and the union of the two sets
  lies in [1,m+1] and avoids m.
- In `isV_pred_of`, `2k ≤ m` follows, because both sets lie in [1,m].
- In `top_mem`, `1 ≤ k` follows, because A contains 1. The condition `2k ≤ m` does not follow, but it is not needed: if n were not in B, then A ∪ B would
  lie in [1,m], which gives 2k ≤ m. For n = 2k the statement is true as well.

So the condition weakened in `clone_inv` could be dropped altogether. No change is required.

**N8. A pointer from the older statement** (`SGCrit/SpecH.lean:19-20`). `stmt_critical_rec` remains correct, but a reader should learn that `SGCrit.SpecJ` has
a version that needs only the lower bound instead of [KS2, Theorem 1.1].

**N9. The hand proof** (text only; nothing is wrong).

- The second half of (E), for 1 in X, is used only to exclude y = 1 in case 3b (i). There y = 1 does not occur, because L_1 always has an exceptional
  colour. The Lean proof uses only the first half.
- In (H), the case "n in X, n-1 not in Y" should also mention the induction hypothesis for n-1 and the final use of (A).
- The paragraph "Check" says that XG(n,k) is computed from the definition of alternators. The program uses the parity criterion of Lemma 9.1, which is
  equivalent.
- The status line is out of date.

## Answers to the questions

### 1. The statements

They say what their documentation says, apart from S2.

- **The graph.** `XG n k` has as vertices the independent k-subsets of the cycle on 1, ..., n, and as edges the almost-interlacing pairs of Section 9 of the
  note. `XGks n k` uses the definitions of [KS2, Sections 2 and 3]: admissible intervals, switching one interval after the other, alternation along
  1, ..., n. I compared these definitions with the text of [KS2], and both Lean versions with each other on all pairs for n ≤ 12.
- **The deleted edge.** `deleteEdges {s(A, B)}` removes exactly the edge AB.
- **The number of colours.** `n - 2 * k + 1` is read as (n - 2k) + 1. For n ≥ 2k the subtraction is exact. For n < 2k and k ≥ 1 there are no vertices, so
  there is nothing to prove.
- **Range.** The first three statements cover all k ≥ 1 and n ≥ 2k, as [KS2, Theorem 1.1] does. The last one covers k ≥ 1 and n ≥ 2k + 1, as
  [KS17, Theorem 1] does (n > 2k).
- **Lower bounds.** The hypotheses are the inequalities "≥" of χ(XG(n,k)) = n - 2k + 2 [KS2, Theorem 1.1] and of χ(QG(n,k)) = n - 2k + 2 [KS17, Theorem 1].
  They are assumed only for the given n and k, so less is assumed than the theorems give. This is a faithful form. Under `KSRecEq` the two graphs are
  equal, so in the last statement the bound may be taken from either paper.
- **Not vacuous.** For every k ≥ 1 and n ≥ 2k the pair {1, 3, ..., 2k-1}, {2, 4, ..., 2k} is an edge. The lower bound was confirmed by exact search in 18
  small cases (below). `KSRecEq` is satisfied by the family defined by the recursion (`labK_rec`, `labK_recInv`). That family gives exactly XG(n,k) in my
  own computation for all k ≥ 1 and 2k + 1 ≤ n ≤ 13.
- **Hidden hypotheses.** None. The new files contain no section variables, no axioms and no unfinished proofs.

### 2. The hand proof and the Lean proof

I derived every step again. The points that need care are the following. Here S = X ∪ Y or A ∪ B, and the d_i, c_i belong to an alternator.

- **(A), (B), (C), (D).**
  - (A): going up, n lies in all intervals [d_i, c_i] and not in S, so it changes no count. Going down, no d_i exceeds max A ≤ n-1, by Lemma 9.2.
  - (B): if {1, n-1} ⊆ A and n is not in B, the gap {n} lies between two elements of A. By Lemma 9.1 it contains some d_i, and then [d_i, n] misses S,
    against Lemma 9.2.
  - (C): if n-2 were in A, then n-1 would be some d_i, and [n-1, n] misses B. All d_i are at most n-2, so moving n to n-1 changes neither the order nor the
    counts. The new set is independent in C_{n-1}, because A contains neither n-2 nor 1.
  - (D): the removed elements lie in every interval, so each count drops by one. A pair with c_1 = 1 has [d_1, 1] ∩ S = {n-1, n}, so it switches no
    remaining element and can be dropped.
- **(E).** Suppose that the two largest elements z1 < z2 of S are both in X. By Lemma 9.1 the gap between them contains an element e of the alternator.
  Since 2k-1 elements of S are at most z1, we have e > z1 ≥ 2k-1 ≥ k, so e is some d_i. But [d_i, n] contains no element of Y, against Lemma 9.2. For 1 in X
  the same argument works in the gap from max S to 1.
- **(H).** For n = 2k one set contains n and the other n-1, so (D) applies, and no separate base case is needed. Otherwise induction with (A), (B) and (C)
  works, because core(X) does not depend on n and does not change when n is moved to n-1.
- **Case 3a.** b contains n-1, so a set with the core b that is a vertex must contain 1, because n is next to n-1. By (B) the other set contains n. So AB is
  the only edge with the cores a and b.
- **Case 3b.** ℓ ≤ n-2, and ℓ ≤ n-3 if ℓ is in b, so the colours [n-1] and [n-2] that the exceptional rule uses are indeed new. The numbers add up:
  (ℓ - 2k + 2) + (n - 1 - ℓ) = n - 2k + 1, and ℓ ≥ 2k - 1.
  - (i): two sets with old colours and equal colours have the cores a and b. Write them as L_y and O_x. By (E), x > ℓ. In case I this leaves y = n and
    x = n-1; in case II it leaves x = n and y = n-1. Both give AB.
  - (ii): if t is not the extra element of X, then X = L_1 with t = n-1 (case I), X = L_1 with t = n-2 (case II) or X = O_{n-2} with t = n-1 (case II). Each
    is excluded as the text says, by a common element, by (C) or by (B).
  - (iii): two exceptional sets of equal colour have the same core or the same extra element, so they meet.

The Lean files match the text:

| Text | Lean |
|---|---|
| (A) up, down | `almostInter_succ`, `almostInter_pred` |
| (B), and going down several levels | `top_mem`, `isV_pred_of`, `almostInter_down` |
| (C) | `clone_inv` (with 2k ≤ n - 1, which covers n = 2k + 1) |
| (D) | `fill_core`, `fill_down` |
| (E), first half | `no_two_above` |
| (H) | `core_down` |
| n = 2k; case 1; case 2; case 3 with k = 1; case 3a | `col_base`; `col_old`; `col_clone`; `col_one`; `col_core` |
| case 3b, the colouring | `col_label` with the label `lab₁` (case I) or `lab₂` (case II) |
| case 3b (i) | `lab₁_old`, `lab₂_old` |
| case 3b (ii), (iii) | `lab₁_sep`, `lab₂_sep` |
| the induction | `exists_col` |

`xt X` is the element of X outside core(X). The first two branches of `lab₁` and the first three of `lab₂` are the exceptional rules of cases I and II, and
the last branch is the basic rule max core(X). The colour [t] is the number t + 1 - 2k, and "any old colour" is 0. With this choice the Lean functions,
transcribed by hand, and the colouring of the text are the same function in every case I computed.

### 3. Tests with my own program

The program was written from the text of the hand proof, before I read the program that comes with it. "Any old colour" was chosen at random.

**The colouring.** For every edge AB in the ranges below, all colours lie in 0, ..., n - 2k, and AB is the only edge whose ends have equal colours. This was
checked on every edge of XG(n,k). There were 444,091 edges AB and no failure.

| k | n | | k | n |
|---|---|---|---|---|
| 1 | 2-20 | | 6 | 12-18 |
| 2 | 4-20, 22, 28 | | 7 | 14-19 |
| 3 | 6-19 | | 8 | 16-20 |
| 4 | 8-17 | | 9 | 18-21 |
| 5 | 10-17 | | 10 | 20-22 |

**The test can fail.** Without the exceptional rule of case 3b, the colouring is not proper for 105 of the 161 edges of XG(9,2), 511 of the 637 edges of
XG(11,3) and 507 of the 633 edges of XG(12,4). Leaving out only the rule for L_1 gives the same counts. Giving O_{n-2} the colour [n-2] fails for 35, 175 and
138 edges.

**The separate facts.** Lemmas 9.1 and 9.2, (A)-(E), (H) and the claims inside cases 1, 2, 3a and 3b (29 claims) were tested on all edges, with no failure:

- k = 1: n = 2, 3, 4, 6; k = 2: n = 4-10; k = 3: n = 6-13; k = 4: n = 8-14;
- k = 5: n = 10-14; k = 6: n = 12-15; k = 7: n = 16.

**Definitions.** The definition of [KS2] and the two conditions `CS` and `AltOK` of the Lean files give the same edges on all pairs of disjoint vertices, for
all k ≥ 1 and 2k ≤ n ≤ 12.

**Lean against text.** The colourings agree value by value, and the hypotheses `t1`-`t4` of `col_label` hold for both labels:

- k = 1: n = 2, 3, 5; k = 2: n = 4-12, 14; k = 3: n = 6-13; k = 4: n = 8-13;
- k = 5: n = 10-14; k = 6: n = 14, 15; k = 7: n = 16.

**Lower bound.** An exact search shows that XG(n,k) has no proper colouring with n - 2k + 1 colours, and has one with n - 2k + 2, in 18 cases:

- k = 1: n = 2, 5; k = 2: n = 4-8; k = 3: n = 6-9; k = 4: n = 8-10; k = 5: n = 11, 12; k = 6: n = 13, 14.

The search did not finish within its time limit for (n,k) = (11,4), (13,5) and (15,6).

### 4. The documentation

It is accurate apart from S1, S2 and the nits N1, N3 and N4. The results and ranges of [KS2] and [KS17] are quoted correctly, and both papers are described
neutrally throughout the library.

### 5. Other points

- Hypotheses that are not needed: N6 and N7.
- Statements that could be stronger at no cost: N5 (a version for the graph of [KS2]).
- Names: none is misleading.

## Limits

- I did not compile the library. The log of a development build shows exit status 0 and no messages for the new files. It lists only the axioms `propext`,
  `Classical.choice` and `Quot.sound` for `core_down`, `exists_col` and the proofs of the four statements. The sources in that log have the same SHA-256 sums
  as the files reviewed here.
- The named input `KSRecEq` and the lower bounds from [KS17] and [KS2] are taken as given. They were not re-derived.

SHA-256 of the reviewed files:

| File | SHA-256 |
|---|---|
| `SGCrit/SpecJ.lean` | `a62450924834a69f8b0ca063fb2bb01e63f78e2c02d0412d3c41e6c6297c2836` |
| `SGCrit/QGXG/CoreDown.lean` | `3a05533f318a9c4e1669babfa906ade6a8e8f810d589bb54b278fc1f22c56cf6` |
| `SGCrit/QGXG/Col.lean` | `84a0786549b5f8a51bbf566239c46d50a18686b4af3d71292e20ecf818bfc294` |
| `SGCrit/QGXG/ColInd.lean` | `f52d8e02449b3e1a82a36ef22a75fd86bb513ce4254f06b93e623938de6e3df0` |
| `SGCrit/QGXG/Crit.lean` | `aa539069945700e5595d26154f9613e3ffeee13e7ff656e32825e1d2e62bb1ff` |
| `SGCrit/QGXG/Conv.lean` | `1a8ec94e9d836c4f874759b7f8b374bfd21b9a4d40f406650cfcc13935e63c33` |

## Follow-up

Checked: the current files of version 8 of the library, the draft of version 6 of the note (SHA-256 of its source `956533a9666c15a7...`), and the README text
of version 8. Outside comments, only these things changed since the report above: the new statement `stmt_xgks_critical` with its proof, the import in the
root module, and seven new lines of the axiom check.

**Verdict: SOUND.** All findings are resolved. What is left are small points of wording, and the check of the final build.

| Finding | Result |
|---|---|
| S1 | Resolved. The root module imports `SGCrit.QGXG.Crit`, the axiom check has the seven lines, and the root text describes the new results correctly. |
| S2 | Resolved (`SpecJ.lean:15-18`, `Crit.lean:47-48`). |
| N1 | Resolved. |
| N2 | Resolved (`CoreDown.lean:14-15`). |
| N3, N4 | Resolved. |
| N5 | Resolved. `stmt_xgks_critical` is the right statement, and it follows from `xg_critical` by `xg_eq`. |
| N8 | Resolved (`SpecH.lean:21-22`). |
| N6, N7, N9 | No change was needed. |

**The comments and version 6 of the note.** The numbers in the comments are right: Lemma 9.8 (recursion), Lemma 9.10 (descent), Proposition 9.11 (equality),
Corollary 9.12 (homomorphism), Proposition 9.13 (colouring). I read the proofs of these results in the draft and found them correct. For Lemma 9.8 I
compared the new part of the proof with the steps of [KS17, Section 4].

`KSRecEq` follows from Lemma 9.8 as stated in the draft:

- Parts (1) and (3) are equalities. They give `base`, `one` and `swap` of `KSRec`, and `base`, `one_old`, `one_new` and `swap` of `KSRecInv`.
- In part (2), the right inclusion gives `step`; leaving out the non-singularity condition only enlarges E_3. The left inclusion gives `old`, `clone` and
  `fill`.
- The case distinction in `g'` is the one of the note, because V_0(m,k) = V(m-1,k) [KS17, Lemma 3], which the note recalls before the lemma.

`ConvRec.lean` says that E_3 ⊆ E_4, and Remark 9.14 says that EB(n,k) = E_1 ∪ E_2 ∪ E_4. Both hold in my own computation for all k ≥ 2 and
2k + 2 ≤ n ≤ 14.

**Open points.** None of them affects a theorem.

- **O1. The final build.** I could read a log made after most of the changes (exit status 0, no messages). It does not cover the root module, the axiom check,
  `SpecF.lean`, `Conv.lean` and `Fan/Thms.lean`, and one comment in `Col.lean` was re-wrapped later. In these files only comments, the import and the axiom
  lines changed. The axioms of `xgks_critical` do not appear in any log that I saw. So the full build of the final files, with the axiom output for all 106
  declarations, still has to be checked.
- **O2. `SGCrit/SpecF.lean:32-33`.** "`SGCrit.SpecJ` states that the edges are critical, without [KS2, Theorem 1.1] as a named input" leaves out a
  hypothesis: the lower bound for the chromatic number is assumed, and for `XG(n,k)` it is the first part of [KS2, Theorem 1.1]. Suggestion: "states that the
  edges are critical, given the lower bound for the chromatic number".
- **O3. `SGCrit/SpecH.lean:7-9`.** That the two further results "are not needed here" is true for the equality, but `stmt_critical_rec` in the same file uses
  [KS2, Theorem 1.1]. Suggestion: "are not needed for the equality".
- **O4. `SGCrit.lean:70`.** The line is not wrapped, and "It proves" can be read as "the note proves". Suggestion: "This record proves".
- **O5. README, "Theorem 1.5 (version 8)".** `critical_rec` is called "an earlier form", but it is new in version 8 (suggestion: "another form"). The theorem
  `core_down` is in `SGCrit/QGXG/CoreDown.lean`, not in one of the files named at the top of the section. "`KSRec`, from version 6" should say "version 6 of
  this record", because the next sentence is about version 6 of the note.
- **O6. README, "Not formalised".** For [KS2, Theorem 1.1] add that its first part is the hypothesis of `xg_critical` and `xgks_critical`.
- **O7. README, "Review".** The text says that the first two reports on version 8 compared the files with version 5 of the note. The report above did so too;
  only this follow-up uses version 6.

Otherwise the README passages that I read agree with the library: the statements, the numbers, the list of files changed since version 7 and the count of 106
declarations. The work of other authors is described neutrally in all these texts.
