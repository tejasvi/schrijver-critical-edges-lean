# Audit 12A: Theorem 4.4

Audited: the statement `SGCrit/SpecN.lean`, the proof in `SGCrit/Shape/ChainKey.lean`, `ChainStuck.lean`, `ChainCol.lean`, `ChainThm.lean`, the changed text in `SGCrit.lean`, and the 14 new
lines of `AxiomsCheck/SGCritAxioms.lean`. Compared with version 8 of the note: Section 2 (special edges, `Q_e`, `c_e`, `Z_e`), Section 3 (the colouring), Theorem 4.4 and Lemma 4.5. Positions are
`0, …, n - 1` as in Lean; `T = V ∪ W`, `D` is its complement, `d = n - 2k`, and `T_j = T \ S_j`.

## Verdict: SOUND

`stmt_chain` says what Theorem 4.4 says, and it covers exactly the same edges. The Lean proof is the proof of the note, with the same colouring and the same counting. I found no blocking finding, no
finding that should be fixed before publication, and nine nits.

| kind | number |
|---|---|
| B (blocking) | 0 |
| S (should fix) | 0 |
| N (nit) | 9 |

This verdict rests on reading the sources and on my own tests. I did not compile the files (see "What I did not check").

## Findings

**N1. `SGCrit/SpecN.lean:19–20`, "Both statements".** The sentence "Both statements have no named input; they are proved in `SGCrit.Shape.ChainThm`" follows directly after `stmt_long`, which is proved in
`SGCrit.Shape.LongThm`. *Fix:* "`stmt_chain` and `stmt_chain_colouring` have no named input; they are proved in …".

**N2. `SGCrit/SpecN.lean:13–20`, `r = 0` and `d = 0`.** The header describes `R` as the run after `P_0` and says that `C_1` starts at `t + r`. The Lean form also allows `r = 0`; then the position `t` belongs to
`T` (if `t < n`), and the first `t` positions lie inside a longer component. It also allows `d = 0`. Both are harmless (answer 1). "For `r = 1` the theorem contains Theorem 4.2 (`stmt_long`)" is right for `d ≥ 1`;
`stmt_long` in Lean also includes `d = 0`, and there only `r = 0` is possible. *Fix:* one more sentence, for example "`r = 0` and `d = 0` are allowed; this gives no further edges with `d ≥ 1`", and "for `d ≥ 1` and `r = 1`".

**N3. `SGCrit/Shape/ChainKey.lean:10–11`.** "`q` is the first position where `X` agrees with `W`" should read "the first position in `V ∪ W` where …", as in line 53. Outside `V ∪ W` all four sets agree, so the
sentence as it stands would give the first position of the run.

**N4. `SGCrit/Shape/ChainKey.lean:66–87`, fields of `CEdge`.** The header explains the fields `long`, `run`, `next` and `single`, but not `alt` (across a run of length one the ends change between `V` and `W`) and
not `room` (`t ≥ 2r` if `q = t + r` occurs). *Fix:* a short docstring for each of these two fields. One may add that `next` and `alt` are the only places where interlacing is used.

**N5. `SGCrit/Shape/ChainStuck.lean:7–9, 22–26`, `stuck_cases`.** Two remarks.
(a) The header says that `U` contains "all elements of `T_j` but one"; the theorem says "all elements except possibly `u`". (By counting, `u ∉ U` is true.)
(b) In the theorem the possibility `1 ≤ j ∧ u + 2j = t` is redundant, because `T_j \ {t - 2j} = T_{j-1} \ {t - 2j + 1}`, which is the other possibility for `j - 1`. So the first alternative can be shortened
to `T_j \ {t - 2j - 1} ⊆ U`, and one case of `col_of_stuck` disappears.
*Fix, one of two:* shorten the statement; or record in it what the proof already knows, `U ∩ D = {t + j}` and `u ∉ U` in the first alternative, and `U ∩ D = {t + j, t + j + 2}` and `t - 2j - 1, t - 2j - 3 ∉ U`
in the second. With a count of elements this is the full Lemma 4.5, and then the text could say so.

**N6. `SGCrit/Shape/ChainKey.lean:116`.** `CEdge.D_ne` is not used anywhere. *Fix:* delete it.

**N7. `SGCrit/Shape/ChainKey.lean:385, 465`, `no_typeA` and `no_typeB`.** Neither theorem has a docstring, and both say more than their names. `no_typeA` does not assume `q₀ ∈ V`: it only uses that `X₀` misses
`U`. `no_typeB` assumes neither `q₀ ∈ W` nor that `Y₀` misses `U`: it says that no stuck vertex contains a colour `q₀ - 1` of type A or B at all. *Fix:* a docstring for each. (`all_chain` could then use
`no_typeB` for both constructors.)

**N8. Names.** `SGCrit.Shape.IsSpecialPair V W X Y` (`SpecN.lean:27`, for vertices) and `SGCrit.IsSpecialPair k V W X Y` (`Spec2.lean:63`, for sets) have the same short name and different arguments. In
`ChainKey.lean:94`, `InT` means "in `V ∪ W`", while `T` is a different set in `card_sdiff_eq`, `count_contra` and `stuck_cases`. *Fix:* another name for the new definition, or a cross-reference in its docstring;
perhaps `InVW` for `InT`.

**N9. `SGCrit.lean:141–145`.** The summary says that a long run "may follow the long component" and does not say that there are conditions. *Fix:* add "under conditions on the lengths of the runs, see
`SGCrit.SpecN`". Also, the vertices of Lemma 4.5 meet the complement of `V ∪ W`; the text describes them as "the vertices all of whose elements outside `V ∪ W` are blocked", which would include all special vertices.

## Answers

### 1. The statement

**Dictionary.** Let the first `t` positions be a component `P_0`, with `n - 1 ∉ T`. Every other component is an interval behind `P_0`, and on every component a special edge `{X, Y}` agrees with `(V, W)` or with
`(W, V)`.

* `FirstFlip t V W X Y q`: a component that contains a position below `min(Q_e)` has a smaller minimum than `Q_e`, so it is not flipped. Positions in `D` always count as agreeing. So `FirstFlip` holds for
  exactly one `q`, namely `q = min(Q_e)`. The first condition in `FirstFlip` selects the order of the two ends in which `X` agrees with `V` on `P_0`. For `{X, Y} = {V, W}` it never holds, in either order; so
  "for every special edge other than `{V, W}`" is built in.
* `single`: `q = t + r` means `Q_e = C_1`. Since `q - 1 ∈ D` and `q ≥ t ≥ 2`, the condition "`a + 2 = q` for some `a ∈ T`" says that the run just before `Q_e` has length one. There is no problem at the end
  of the cycle.
* `room` is the last hypothesis of the theorem. It matters only for `r ≥ 4`: if `Q_e = C_1` for some `e`, there is a second run, so `d ≥ r + 1` and `t ≥ r + 3`.
* Rotations and one reflection generate all symmetries of the cycle, as in "after a rotation and possibly a reflection". Exchanging `V` and `W` does not change the form (`ChainForm.symm`).
* If `C_n[T]` is connected, then `t + r = n`, the field `next` is empty, and there is no first flipped position. What remains is `t ≥ d + 2`, as in the note. The note cites [ST20, Proposition 21] for this case; in
  Lean the same colouring covers it.
* Subtraction occurs only in `n - 2k`, and an edge exists only for `n ≥ 2k`. The other conditions are written as sums.

**More general than the note?** Only formally: `P_0` may be the last part of a component, `r = 0` is allowed, and `d = 0` is allowed. For `d ≥ 1` this gives no new edges. Extend the first `t` positions to the whole
component `P`, and let `r'` be the length of the run after it. The first flipped components stay the same, since `P` is never flipped. If `r ≥ 1`, then `r' = r`, and `t` only becomes larger. If `r = 0`, then
`q = t` is impossible, so the run before every `Q_e` has length one; hence `r' = 1` whenever `Q_e` comes just after that run, and `t ≥ 2`. For `d = 0` the graph is a single edge. The tests confirm this (T1).

**Hidden or vacuous?** No. Many edges satisfy the hypotheses; for `n = 19` and `k ≥ 6` they hold for 229 of the 1723 edges up to symmetry, and 104 of these have a special edge with `Q_e = C_1` and `r ≥ 2`. The
hypothesis `Interlacing` is needed: `V = {0,2,4}`, `W = {1,5,7}` in `SG(8,3)` has the form `ChainForm` after a rotation but is not interlacing.

### 2. `ChainKey.lean`

The objects are those of the proof. In the numbering of the note, `S_j^e = (Y_e \ P_0) ∪ (W ∩ [1, t - 2j]) ∪ (V ∩ [t - 2j + 1, t])` and `f(S_j^e) = t + 1 + j`; shifted by one this is `S` and the constructor `Col.C`.
`Col.A` and `Col.B` give `c_e = q - 1` to `X_e` or `Y_e`. `Col.C` asks for `r ≥ 2`, so kind 1 and kind 2 do not overlap. `Stuck` is "meets `D`, and every element of `U ∩ D` is blocked". That `S_j` is
independent is not proved in Lean and not needed: the colouring is defined on all sets, and `col_of_stuck` starts from an independent set.

The maps are right. A chain colour `t + j` in `U` is blocked by `S_j`, so `U` misses `S_j`.

* `no_typeA`: `t - 2 - 2j` is in `W` and below `t - 2j`, so it is in `S_j` and not in `U`. It is not negative because `2j + 2 ≤ 2r ≤ t`. For type A, `c - 1` is in `W` and next to `c ∈ U`.
* `no_typeB`: for `j ≥ 1`, `t + 1 - 2j` is in `V` and in the `V`-part of `S_j`. For `j = 0` the image is `t - 1`, which is next to `t ∈ U`. The images of `t` and `t + 1` coincide, but `U` does not contain both. For type B,
  `c - 1` is in `V` and next to `c ∈ U`.
* The images of chain colours are below `t`; those of type A and B are at least `t + r` if `r ≥ 2` (`typed_ge`). All images are below the largest colour `c₁ = q - 1`, so `q` is missed.

The note maps the chain colours in Case A into `W ∩ [1, t - 2j_1]` by counting; the explicit map in Lean is a small simplification.

### 3. `ChainStuck.lean`

`stuck_cases` corresponds to the forms: `j = 0` and `u = t - 1` is (i); `j ≥ 1` and `u ∈ {t - 2j - 1, t - 2j}` is (ii); the second alternative is (iii), because `T_j ∩ T_{j+2} = T_j \ {t - 2j - 1, t - 2j - 3}`. It states the
inclusion that the proof needs, not the full lemma (N5).

It is right that the equality of the two special edges in form (iii) is not needed. Lean takes the special edge `e` of the smallest colour `t + j`. From the largest colour `t + i`, blocked by some `S_i^{e'}`, it uses
only positions below `t`, and there `S_i^{e'}` does not depend on `e'`. This gives `i - j` positions in `T_j^e \ U`, and counting gives `i = j` or `i = j + 2`. Everything after that is about `e` alone. Nothing is lost:
the conclusion implies `e' = e`, since `U` contains `X_e \ P_0` and misses `Y_{e'} \ P_0`, so `Y_{e'} \ P_0 ⊆ Y_e \ P_0`, and these two sets have the same number of elements.

`col_of_stuck` finds `S_j, S_{j+1}, S_{j+2}` (or two consecutive members of the chain), as in part (a) of the note. `stuck_common` uses the position `t + 1 - 2r`, which is the element `t - 2r + 2` of part (b).

### 4. `ChainCol.lean`

`colour` is the colouring `f` of the note, with free choice where the note says "an element". A special vertex in `Col` gets its colour, a vertex that meets `D` gets an element that is not blocked, and all others get `s`.
The case distinction in `colour_proper` is complete:

* the same colour in `D`: special and special (`exists_flip`, `not_both`), special and not special in both orders (the colour is not blocked), two vertices that both contain the colour;
* one colour in `D` and `s`: nothing to prove;
* both `s`: two special vertices (`some_end`), a special and a stuck vertex in both orders (`col_of_stuck`), two stuck vertices (`stuck_common`).

The number of colours is `|D| + 1 = n - 2k + 1`.

### 5. Tests

I wrote my own programs from the Lean definitions, and separately from the text of the note for T1. "Normal form" means `(V, W, t, r)` with all fields of `CEdge`. The colouring was tested for *all* choices that
`colour` allows: no two disjoint vertices other than `V, W` have a possible colour in common. All tests passed.

| test | size | result |
|---|---|---|
| T1: hypotheses of `stmt_chain` = hypotheses of the note | all 4077 interlacing edges with `n ≤ 12`, `d ≥ 1`; one edge per symmetry class for `n = 13, …, 19` (15441 classes) | no difference |
| T1: the same for every single position of `P_0`, with `t` and `r` | `n ≤ 12` all edges, `n = 13, …, 18` classes; 1753 positions | no difference |
| T1: every edge of Theorem 4.2 has the form with `r = 1` | the same edges as in the first line | yes |
| T2: colouring, special edges, stuck vertices | all 4825 normal forms with `n ≤ 18`, including short `t` and `r = 0`; for `n ≤ 13` also edge by edge (139243 edges, counted once for each normal form) | no failure |
| T2: the same for `r ≥ 4` | all 456 normal forms with `n - 1 ∉ T`, a special edge with `q = t + r`, `n = 15, …, 24`; also `n = 25`, `r ≥ 5` (90) and `n = 27`, `r = 8` (1) | no failure |
| T3: `stuck_cases`, the full Lemma 4.5 with equalities, `col_of_stuck`, `stuck_common` | all stuck vertices in T2: 703 for `n ≤ 18`, 5376 for `r ≥ 4`; form (iii) occurs 22 and 1060 times | no failure |
| T4: the maps of `no_typeA`, `no_typeB`: image, injectivity | all blocked colours of all vertices: 1090 for `n ≤ 14`; 17812 for `n = 18, 20` with `r ≥ 4` and `n = 21` with `r ≥ 5` | no failure |
| T5: `FirstFlip` holds exactly for `min(Q_e)`; run of length one if and only if `q - 2 ∈ T`; `S_j` has `k` elements for `2j ≤ t` | 293 special edges with `n ≤ 16`; 1261 sets `S_j` | no failure |
| T6: `Interlacing` means that `V` and `W` alternate | all 1627 pairs of disjoint vertices with `n ≤ 10` | yes |
| T6: `long` holds if and only if every vertex meets the first `t` positions | 483 triples `(n, k, t)`, `n ≤ 14` | yes |

Negative controls. Each changed version failed, as it should, except the last one, which led to N5 (b):

* *One hypothesis dropped on the Lean side in T1* (all 4657 symmetry classes with `n ≤ 17`, `d ≥ 1`): without `long` 2545 classes differ from the note, without `single` 31, without `room` 1.
* *Chain colours changed* (`S_1` gets the colour of `S_0`; only `Y_e` coloured, with the last element of the run; the chain colours in reverse order): in each version the colouring is improper for all 11 normal forms with
  `n = 10, …, 13` that have a special edge with `q = t + r` and `r ≥ 2`, and for all 8 with `n = 18`, `r ≥ 4`; it stays proper for the other 401 with `n = 10, …, 13`.
* *`t ≥ 2r` violated:* the construction fails in `SG(16,5)` for `t = 8`, `r = 5` (there `S_4 = V`). It also fails for the example after Theorem 4.4 in the note (`SG(23,7)`, `t = 11`, `r = 6`), exactly as described there: in
  the numbering of the note, the vertex `{2,4,6,8,10,17,19}` is stuck, with `19` a colour of type A, and it is disjoint from `X_e`, which has the colour `s` as well.
* *`single` violated:* improper for all 8 normal forms with `8 ≤ n ≤ 13`. *`t ≥ d + 2` violated:* improper for 14 of 4075 normal forms with `6 ≤ n ≤ 13`.
* *Bounds in `stuck_cases` sharpened* (`j + 3 ≤ r`, or `j + 5 ≤ r`): both versions are false. *The possibility `u = t - 2j` left out:* no failure for 749 stuck vertices.

Two by-products. The converse of Lemma 4.5 held in all tested cases: every set of one of the forms (i)–(iii) was a stuck vertex. And the reflection in the statement is needed: for `n ≤ 16`, 9 of the 187 classes that have
the form have it only with, or only without, a reflection.

### 6. Documentation

The descriptions of the statement, the objects, the maps and the colouring are accurate up to N1–N5, N7 and N9. The changed sentence and the new paragraph in `SGCrit.lean` are right: Theorem 4.4 has no named input, and
Lemma 4.5 is proved "in the form that the proof needs". I found no remaining sentence in the sources that says that Theorem 4.4 is not formalized. Both rules are kept: the new text says nothing about proofs of other authors, and it
claims no priority.

### 7. Other remarks

* Unused: only `CEdge.D_ne` (N6). All fields of `ChainForm`, `CEdge` and `FlipAt` and all hypotheses of the main lemmas are used.
* `long` is used only for `t ≥ 2` and in `meets`, and `t ≥ d + 2` is equivalent to "every vertex meets the first `t` positions"; so nothing is given away there.
* `stuck_cases` could be the full Lemma 4.5 at almost no cost (N5).

## What I did not check

* I did not compile anything. That the files compile, and that the axioms are only `propext`, `Classical.choice` and `Quot.sound`, I take from the authors. A text search found no `sorry`, `axiom` or `native_decide` in the
  library, and the 14 new names in the axiom check all exist.
* Questions 6 and 7, the completeness of the cases in question 4, and the comparison of the proofs step by step I answered by reading only. The tests support answers 1 to 4, but they do not evaluate the Lean terms themselves.
* My programs are a second implementation of the definitions. They cannot exclude a difference between my reading and the meaning of the Lean text, although I compared them line by line.
* I did not audit again the older files that the proof uses. All of them are identical to the previous version. I read the definitions and lemmas used here: rotations, reflections, `Interlacing.alt`, `alt_nbr`, the transfer of
  colourings, and `critical_of_colouring`. I did not read the proof of the lower bound `χ(SG(n,k)) ≥ n - 2k + 2`.
* The colouring tests are complete only for `n ≤ 18`; beyond that they cover the families with `r ≥ 4` listed above.
* For question 6 I read only the text inside the Lean sources, not a README or other files of a release.

## SHA-256 of the files as read

The hashes were the same at the beginning and at the end of the audit (`SpecM.lean` was hashed only at the end).

```
aabb07dacaafdcfd42f0a0b55c7ea8b5f9ce563f5283baef80a2f89e4e01daad  SGCrit/SpecN.lean
b5f1aba3b9b6194c863fc796a5afa5b5cf8c727ad020feb92f191da321c80c74  SGCrit/Shape/ChainKey.lean
196ed3ef4f7e123e6783570b1b06b5c6a3105806689abc388c382375d92fa5c5  SGCrit/Shape/ChainStuck.lean
5439d5a0129f90e42321048791cefd972cd4eddf9c6b41d8202dca6a0b282eab  SGCrit/Shape/ChainCol.lean
3eebb91444d6acd9d2eb6074d3b5c5e6465f61a1fd9cb8117d5c9d4083ad80b9  SGCrit/Shape/ChainThm.lean
8460a4748b77d2a54222d0079a04b70994ecac78833c8bc326b6b55b1fbe56ce  SGCrit.lean
3b47b1e1e4fcb514c7fdb92acb6bc1baf8f7382fbe2baf7f19dbaa5cd12c4d29  AxiomsCheck/SGCritAxioms.lean
62e82817c594baff8c26491c5c4f84f18bceee451f3747e33f69181beb458bb5  SGCrit/Spec.lean
8b1d65e06f408938c6c2b096140983ba679ccac65eb2c4a1f96a5c5f366ea814  SGCrit/Spec2.lean
f4502da93323d3c634750915943659fd98d7eb57d4a19f5aa33e1a0bca9710d7  SGCrit/SpecM.lean
c0faea480b33914ae61a5728de6aa7ae08c1c1c90e0151880a8f8a9ea9b1e645  SGCrit/Basic.lean
8cb4b083c2c4b50070d2139f4c5a663a0f73d632cc90314aa4f5931cde820d4f  SGCrit/Arc.lean
7bf786da5bdcf1331b67722d69972eab75e4f5d0ca1fde2883b28dd4884aa532  SGCrit/Shape/Word.lean
bb851d5e891cd15c3eadd38def53486af550e597e0f2837e1f8348679fc5ab62  SGCrit/Shape/LongThm.lean
bd858153d03c6ae8b1d9dfb7991ad18e226213dbe5f18ce762978e92149539c6  SGCrit/Main.lean
1a82f19efb30753de507d097d3917b6d20b4e10ba85f05448c0078f1a714577a  the note, version 8 (main.tex)
```

## Follow-up

A second look at the changes that were made after the first part. The old versions that I compared with have the hashes listed above. `T_j`, `D` and `d` are as in the first part.

### Verdict for the changes: SOUND

`lemma45` is Lemma 4.5 of the note, the other eight points are handled as the response says, and nothing else changed in the code. There is one new finding, a nit.

**F1 (nit). `SGCrit/Shape/ChainStuck.lean:4`.** The title still says "Case C of Lemma 4.5 and its consequences", but the file now contains the whole lemma. *Fix (optional):* "Lemma 4.5 and its consequences".

### 1. Is `lemma45` the lemma of the note?

Yes, for an edge in the normal form `CEdge`, with every element `x` of the note written as the position `x - 1`. "Some `e` of kind 2" is `r ≥ 2` and a special edge `{X, Y}` with `q = t + r`.

| form | note (elements) | Lean (positions) |
|---|---|---|
| (i) | `U ∩ D = {t+1}`, `U \ D = X_e \ {t}` | `U ∩ D = {t}`; for `x` in `V ∪ W`: `x ∈ U` if and only if `x ∈ X` and `x ≠ t - 1` |
| (ii) | `U ∩ D = {t+1+j}`, `1 ≤ j ≤ r - 2`, `U \ D = T_j \ {u}`, `u ∈ {t-2j, t-2j+1}` | `U ∩ D = {t+j}`, `1 ≤ j`, `j + 2 ≤ r`; `x ∈ U` if and only if `x ∉ S_j` and `x ≠ u`; `u ∈ {t-2j-1, t-2j}` |
| (iii) | `U ∩ D = {t+1+j, t+3+j}`, `0 ≤ j ≤ r - 4`, `U \ D = T_j ∩ T_{j+2}` | `U ∩ D = {t+j, t+j+2}`, `j + 4 ≤ r`; `x ∈ U` if and only if `x ∉ S_j` and `x ∉ S_{j+2}` |

The conditions on `x` are stated for all `x` in `V ∪ W`. Both parts of each form are equivalences, so they describe `U ∩ D` and `U \ D` completely. Nothing is lost: the ranges of `j`, the two choices of `u`, and the use of one
special edge `e` for the whole form agree with the note. The only thing added is the harmless generality of `CEdge` (answer 1 of the first part). The new `stuck_cases` states the same with `j = 0` and `j ≥ 1` in one alternative, and it implies the old one. Since `U ∩ D` is now recorded, the
possibility `u = t - 2j` is no longer redundant; so N5 (a) and (b) are both settled.

### 2. The other points, and other changes

I compared the old and new files declaration by declaration, with comments removed and with the two names replaced in the old files.

* `SpecN.lean`, `ChainCol.lean`, `ChainThm.lean`: the code is identical. So `stmt_chain`, `stmt_chain_colouring` and `ChainForm` changed only in the name `SpecialEdge` (N8).
* `ChainKey.lean`: all 26 remaining theorems and all definitions are identical; `D_ne` is gone (N6).
* `ChainStuck.lean`: `stuck_cases` has a new statement and proof, `lemma45` is new, and `col_of_stuck` and `stuck_common` have the same statements as before and use the new `stuck_cases`.
* `SGCrit.lean`: only the last paragraph. Axiom check: one more line, for `lemma45`.
* No other file of the library changed. The old names do not occur any more in the changed files, and no other definition has one of the new names.

The new text is right: the header of `SpecN.lean` (N1, N2), "the first position in `V ∪ W`" (N3), the documentation of `alt` and `room` (N4), of `no_typeA` and `no_typeB` (N7), of `stuck_cases` and `lemma45`, and the last paragraph of
`SGCrit.lean` (N9). The two rules for the published text are kept.

### 3. Tests

I wrote `lemma45` and the new `stuck_cases` from their Lean statements, and Lemma 4.5 a second time from the text of the note, with elements and sets. All tests passed.

| test | size | result |
|---|---|---|
| `lemma45` holds, with exactly one choice of the form, the special edge, `j` and `u`; the new `stuck_cases` holds | all 6079 stuck vertices of T3 (703 for `n ≤ 18`, 5376 for `r ≥ 4`): form (i) 1149, form (ii) 3848, form (iii) 1082 | no failure |
| no vertex that meets `D` and is not stuck has one of the forms | all such vertices for normal forms with a special edge with `q = t + r`, `r ≥ 2`: 230353 for `n ≤ 18`; for `r ≥ 4`: 281816 for `n = 15, …, 21` | no failure |
| the Lean statement and the text of the note give the same forms, with the same `e`, `j` and `u` | all vertices in the two lines above | no difference |

Negative controls. Each of the following changes makes the statement false; the number of stuck vertices without a form is given for the 4752 stuck vertices with `n = 22, …, 25` and `n = 27`:

* form (i) left out, or with `t - 2` in place of `t - 1`: 637 each;
* form (ii) with `j ≤ r - 3`: 1274; with `U ∩ D = {t + j + 1}`: 2221; with only one of the two choices of `u`: 1584 each;
* form (iii) left out, or with `T_{j+1}` in place of `T_{j+2}`: 947 each; with `j ≤ r - 5`: 637.

If the hypothesis `t ≥ 2r` is violated, the lemma fails as well: in the example of the note in `SG(23,7)` there are 13 stuck vertices, and exactly one of them, `{2,4,6,8,10,17,19}`, has none of the three forms.

### What I did not check in the follow-up

I did not compile the changed files. That they compile, and what the axiom check says about `lemma45`, has to come from the build. I read the new proof steps and found no error in the argument, but this does not replace the build.

### SHA-256 of the seven files as read

```
aa1769374f71ab0e6d79b85a44335bc01b0d07c23972e745a3aad098a018da2e  SGCrit/SpecN.lean
4e66608897f5a75d02a39882e8982ac4c171db195dc857444938c8e9ddd70c49  SGCrit/Shape/ChainKey.lean
ba8307f451cbcd77fa3b3a54628f9bde97d34ee857c471211bb001b041280bf3  SGCrit/Shape/ChainStuck.lean
e72c8d4727720eecd0df2b6147528e79a12b0876fdf711bd9e260525238b2106  SGCrit/Shape/ChainCol.lean
d0b6283a31c14076a6ed8aa105885e5da83e937a5a5d8a998ae9e8e7374e98b7  SGCrit/Shape/ChainThm.lean
019cafeb618431ab78647682184ab369eee3af0931e28867a00ba666a8649206  SGCrit.lean
194e7205b7a7db1a350844f10198effcd7382980dcc5796d7ec8ad3ae4aec5f7  AxiomsCheck/SGCritAxioms.lean
```
