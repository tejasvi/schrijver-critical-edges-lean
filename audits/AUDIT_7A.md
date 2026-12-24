# Audit 7A: the definitions of [KS2] and their identification with Section 9 of the note

Reviewer: independent, fresh context. Date: 2026-12-24 (UTC).

## Verdict

**SOUND WITH FIXES** (documentation only).

There are no blocking findings. `cIcc`, `Admissible`, `switch`, `switchAlong`, `Interlacing` and `AlmostInter` (namespace
`SGCrit.QGXG.KS2`) formalize [KS2, Sections 2 and 3] as written. `XGks n k` is the graph `XG(n,k)` of [KS2].
`almostInter_iff` is an equivalence with the note's `AlmostInter`, with no hypothesis and nothing assumed. The named input in
`stmt_thm15_ks2` is literally the second sentence of [KS2, Theorem 1.1] ("edge-critical" in the paper's own definition)
at the given `(n,k)`. One docstring overstates what the other named inputs are stated in (S1). The rest are nits.

## Scope and method

What I read:
* [KS2]: the LaTeX source of arXiv:2007.09204v1, read as plain text only (lines 1–135, 136–292, 293–420, 512–530, 806–830).
* The note: the `main.tex` of version 5 of the note, Section 9 (lines 365–502) and lines 85–91. Its recorded
  checksum in the note's `SHA256SUMS` (line 155) is `a7ffcfcd74b0…`, as the request says.
* The output of `diff -rq` between the Lean trees of versions 6 and 7: exactly 7 entries (3 new files, 4 changed files), no hidden files.
* All of `KS2.lean`, `SpecG.lean`, `Thm15KS2.lean`, `SpecF.lean`, `Thm15.lean`, `QGXG/Basic.lean`, the root
  `SGCrit.lean` and the axiom check. The relevant parts of `QGXG/Const.lean`, `QGXG/Move.lean`, `QGXG/Rec.lean`
  (`KSRec`), `QGXG/Base.lean` and `lakefile.toml`.
* The build records: development builds 2 and 3 of version 7, and for comparison the final build of version 6 and
  its development builds.

What I did not do: nothing was built or run on the Lean files, and nothing was hashed. I did not recompute the sha256 lines in the `RESULTS.txt` files.
The file mtimes (02:18:00Z and 02:19:56Z) are earlier than the build starts (02:18:13Z and 02:20:11Z).

## Findings

### Blocking

None.

### Should fix

**S1. `SGCrit/SpecG.lean:30–32`, docstring of `stmt_thm15_ks2`: overstatement about the named inputs.**
The docstring says "Theorem 1.5 with the named inputs stated in the definitions of their sources". Only the [KS2] input
is now stated in its source's definitions. `QG EK n k` is the graph of an abstract family `EK` that is constrained only
by `KSRec`. `KSRec` is the note's Lemma 9.8: inclusions only, a "named input … not proved here" (`Rec.lean:64–68`). So
`KSRec` and "`χ(QG(n,k)) ≥ n − 2k + 2`" ([KS17, Theorem 1]) are stated through the note's reading of the [KS17]
construction, not in [KS17]'s definitions (the complexes `QK(n,k)`). This docstring describes the trust base, and
making that description precise is the point of record version 7.
Suggested fix: "Theorem 1.5 with the named input [KS2, Theorem 1.1] stated in the definitions of [KS2]: under the
recursion of Lemma 9.8 (`KSRec`), if `χ(QG(n,k)) ≥ n − 2k + 2` ([KS17, Theorem 1], about the graph `QG EK n k` of the
label family) and every edge of the graph `XG(n,k)` of [KS2] is critical ([KS2, Theorem 1.1]), then …". The module
docstring of `SpecG.lean` (lines 7–9 and 15–16) is already precise and can serve as the model.

### Nits

**N1. `SGCrit/QGXG/KS2.lean:26–29` (module docstring): the differences from the note are misattributed and incomplete.**
* The docstring says "the note … writes the switched pair through the parity of the number of intervals that contain an
  element (`SwIn`)". The note defines switching by symmetric differences, exactly as [KS2] does (`main.tex` l. 370:
  "replaces `A` and `B` by `A△([d,c]∩S)` and `B△([d,c]∩S)`"). It is the formalization of Section 9,
  `QGXG.AlmostInter` in `QGXG/Basic.lean`, that uses `SwIn`. The note uses the parity description only inside the
  proof of Lemma 9.1.
* The list also omits two differences of form in that formalization: (C4) uses `inDC` (`[d,n] ∪ [1,c]`) instead of the
  cyclic interval, and (C1) is written `c + 1 ≤ k`.

Suggested fix: "The differences from the formalization of Section 9 in `SGCrit/QGXG/Basic.lean` are only of form: it
lists the pairs `(c_i, d_i)`; it writes `[d_i, c_i]` as `[d_i, n] ∪ [1, c_i]` (`inDC`); it describes the switched pair
through `SwIn`; and it reads interlacing cyclically (`AltOK`), as the note does." The conclusion ("only of form") is
correct, and `almostInter_iff` proves it.

**N2. `SGCrit/QGXG/KS2.lean:107–110` (`Interlacing`): the docstring is exact only for disjoint `A` and `B`.**
The formal condition for consecutive `x < y` is `x ∈ A ↔ y ∈ B`. That means "lie in different sets" only when `A` and
`B` are disjoint and cover `x` and `y`. For example, with `x ∈ A ∩ B` and `y ∈ B \ A`, the condition holds but both
elements lie in `B`. This is harmless: [KS2] defines alternation only for disjoint sets, and `AlmostInter` applies
`Interlacing` only to the switched pair of a disjoint pair, which is disjoint by `switchAlong_spec`.
Suggested fix: add "(for disjoint `A`, `B`, as in [KS2])" to the docstring, or define the condition as
`(x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)`.

**N3. `SGCrit/SpecF.lean:24–25` and `:55–56`, `SGCrit/QGXG/Thm15.lean:13–14`: the "proved" pointers name the wrong
declarations.**
* `SpecF.lean` says "that identification is proved … (`SGCrit.QGXG.KS2`, `SGCrit.SpecG`: `stmt_xg_eq`)".
  `stmt_xg_eq` is the statement; the proofs are `SGCrit.QGXG.KS2.almostInter_iff` and `SGCrit.QGXG.xg_eq`.
* `Thm15.lean` cites `thm15_ks2` as part of the identification. It is the theorem that uses the identification.

Suggested fix: name `almostInter_iff` and `xg_eq` for the identification, and `thm15_ks2` for the theorem.

**N4. "which identifies its almost-interlacing pairs with the alternators of [KS2]": pairs are conflated with
alternators.**
The phrase appears in `SpecF.lean:23–24` and `:54–55`, `Thm15.lean:12–13` and `SGCrit.lean:63–64`. It was already in
version 6, but it now sits directly before the new text. The note (l. 379) identifies `X(Π)` with an alternator of
[KS2, Section 3], and hence its almost-interlacing pairs with those of [KS2].
Suggested fix: "which identifies its alternators with those of [KS2, Section 3], and so its almost-interlacing pairs
with those of [KS2]".

**N5. Formatting of the edited paragraphs.**
* `Thm15.lean:14` is 131 characters long; this line is new.
* `SpecF.lean:23` and `:54` are 216 and 217 characters, and `SGCrit.lean:63` is 159; these were already overlong in
  version 6.
* The edits leave a short line ending in "The" followed by "statement that …": `SpecF.lean:26–27` and `:57–58`,
  `SGCrit.lean:67–68`.

Suggested fix: reflow these paragraphs.

**N6. `SGCrit.lean:58`: the list of statement files is incomplete.**
It says "The statements are in `SGCrit.SpecF`". The statements are now also in `SGCrit.SpecG` (`stmt_xg_eq`,
`stmt_thm15_ks2`). The root docstring mentions `SpecG` only for Theorem 1.5.
Suggested fix: "… in `SGCrit.SpecF` and `SGCrit.SpecG`".

**N7. Build provenance: the new work has only development builds.**
* The new and changed modules were compiled in development builds 1–3. These were direct `lean` calls against the
  reused object directory, not a clean build like version 6's final build (in two parts, on a fresh
  object directory).
* I compared the recorded hashes for the 15 dependency modules of the QGXG chain: the 14 files `SGCrit/QGXG/*.lean` of
  version 6 and `SGCrit/SpecF.lean`. For each one, the latest development build of version 6 (build 24, else build 23) recorded the same
  sha256 as the version 6 clean build.
* The unchanged files among them are byte-identical between the Lean trees of versions 6 and 7. `SpecF.lean` and
  `Thm15.lean` (documentation changes) were rebuilt in development build 3. So the risk from stale oleans is low.
* Suggested fix: before freezing record version 7, do a clean full build of the version 7 tree on a fresh object directory, as was
  done for version 6 (parts 1 and 2: 91/91 and 111/111, now with the three new modules and the 71-line axiom check),
  and regenerate `SHA256SUMS`.

**N8. Optional additions for completeness.**
* KS2-phrased corollaries of `thm15_ks2` could mirror the second sentence of Theorem 1.5: `(QG EK n k).Adj A B ↔ A ≠ B
  ∧ KS2.AlmostInter n k A.1 B.1`, and criticality of `QG` under the KS2-stated input. Each follows in one line.
* An explicit non-vacuity lemma for `XGks` could be added, for example "every interlacing pair is an edge of `XGks n k`"
  (witness `C = D = []`, as [KS2] l. 323–325 remarks). This is not needed: see C.3 below.

**N9. `SGCrit/QGXG/KS2.lean:270–279` and `:304–313`: a duplicated block.**
The `hfilt` block appears twice in `almostInter_iff`. It could become one lemma. This is style only.

## Answers to the questions

### A. Faithfulness to [KS2]

Yes. Each definition matches the paper text, and also the definitions of Section 9 of the note (`main.tex` l. 370–379).

1. **`cIcc` (`KS2.lean:92`).** [KS2] l. 152–157 defines `[a,b] = {a, a+1, …, b}`, clockwise from `a` up to `b`, and the
   whole of `[n]` when `b = a − 1`.
   * For `a, b ∈ [n]`, `cIcc` gives `Icc a b` if `a ≤ b`, and `[a,n] ∪ [1,b]` if `a > b`.
   * `b = a − 1` with `a ≥ 2`: `[a,n] ∪ [1,a−1] = [n]`.
   * `a = 1`, `b = n` (the cyclic `a − 1`): `Icc 1 n = [n]`. With ℕ's truncated `1 − 1 = 0`, `cIcc n 1 0 = [n]` as
     well.
   * `a = b`: `{a}`.

   In `AlmostInter` only the wrap branch is reached, since `d ≥ k + 1 > k − 1 ≥ c`. Arguments outside `[n]` never
   occur.
2. **`Admissible` (`:95–96`).** It reads `|[d,c] ∩ A| = |[d,c] ∩ B| = c` and `c, d ∉ A ∪ B`. This is [KS2] l. 181–191
   literally, including that the counts equal the element `c` itself. Disjointness, which the paper presupposes, is
   imposed in `AlmostInter`.
3. **`switch` (`:99–100`).** It is `A ∆ ([d,c] ∩ (A ∪ B))` and `B ∆ ([d,c] ∩ (A ∪ B))`, with the union of the current
   pair. This is [KS2] l. 258–268 literally.
4. **`switchAlong` (`:104–105`).** It is a left fold over `[(d_1,c_1), (d_2,c_2), …]`: it switches at `[d_1,c_1]`
   first, then at `[d_2,c_2]`, and so on. On `[]` it is the identity. This is [KS2] l. 275–278 ("in this order",
   empty sequence = identity). For disjoint pairs the order does not matter anyway: `A ∪ B` is invariant
   (`switch_spec`), and symmetric differences commute. The note says the same (l. 379).
5. **`Interlacing` (`:109–110`).** For consecutive `x < y` in `A ∪ B`, `x ∈ A ↔ y ∈ B`. [KS2] l. 175–179 says "alternate
   on `I` … as we follow `C_n` from the start to the end of `I`", with interlacing = alternating on `[n]`. Since
   `A ∪ B ⊆ [1,n]`, the ℕ order is the order from `1` to `n`, so this is the linear reading, read from `1` to `n`.
   For disjoint sets the condition is exactly "consecutive elements lie in different sets" (see N2).

   The introduction's cyclic phrasing (l. 95–96: "as we go round `C_n`") gives the same graph. `interlacing_iff`
   proves that the two readings agree for every switched pair, so the choice of reading cannot affect `XGks`.
6. **`AlmostInter` (`:115–121`) against [KS2] l. 304–313.**
   * "Pair `AB` of vertices with `A ∩ B = ∅`" is `IsV n k A ∧ IsV n k B ∧ Disjoint A B`.
   * `|C| = |D| = m` is `C.length = D.length`, so `D.zip C` does not truncate.
   * (1) is `C.Pairwise (· < ·)` with every `c` in `[1, k − 1]`. For an increasing list, bounds on every entry are
     equivalent to `1 ≤ c_1` and `c_m ≤ k − 1`.
   * (2) is `D.Pairwise (· > ·)` with every `d` in `[k + 1, n]`.
   * (3) is `∀ q ∈ D.zip C, Admissible n A B q.1 q.2`. Admissibility is checked against the original `AB`, as in the
     paper. With equal lengths it holds for every `i`.
   * (4) is `Interlacing` of `switchAlong n (D.zip C) (A, B)`.
   * The indexing is right: the head of `C` is the smallest element `c_1`, the head of `D` is the largest `d_1`, and
     `zip` pairs `c_i` with `d_i`. This is the paper's correspondence of control pairs (l. 315–320), giving nested
     intervals with `[d_1, c_1]` innermost. The set `X = C ∪ D ⊆ [n]` follows from the bounds. Strict orders exclude
     repeated entries, and `c_m ≤ k − 1 < k + 1 ≤ d_m` keeps `C` and `D` disjoint.
   * Nothing is added or dropped. The paper notes the bound `k + 1 ≤ d_m` is superfluous, and it is kept here too.
7. **Vertices.** `IsV n k A` (`Basic.lean:29–30`) says: `A ⊆ [1,n]`, `|A| = k`, no `x, x+1` both in `A`, and not both
   `1, n` in `A`. These are exactly the `k`-element independent sets of `C_n` (edges between consecutive integers and
   between `1` and `n`, [KS2] l. 138–143, 298–301). `Vtx n k` is the corresponding subtype.
8. **`XGks` (`SpecG.lean:25`).** It is `fromRel` on `Vtx n k`, so adjacency is
   `A ≠ B ∧ (AI A B ∨ AI B A)`, where `AI` is `KS2.AlmostInter`.
   * The symmetrization is harmless: the definition is symmetric in `A` and `B`. Conditions (1)–(3) are symmetric,
     switching exchanges the roles of the two sets, and interlacing is symmetric.
   * `A ≠ B` is automatic for `k ≥ 1`, because disjoint nonempty sets differ.
   * So `XGks n k` is [KS2]'s `XG(n,k)`: vertices are the `k`-element independent sets, edges are the almost-interlacing
     pairs, and it is a spanning subgraph of `SG(n,k)` (l. 323). The definition is also given, harmlessly, outside
     `k ≥ 1`, `n ≥ 2k`.
   * Sanity checks against the paper: for `k = 1`, `C = D = []` is forced and `XG(n,1) = K_n`; for `n = 2k + 1`,
     every pair is almost-interlacing (`almostInter_odd`).

### B. The identification

* **`almostInter_iff` is the right statement, in its strongest form.** It is a pointwise equivalence
  `KS2.AlmostInter n k A B ↔ AlmostInter n k A B` for all `n, k, A, B`, with no hypothesis. `xg_eq` turns it into graph
  equality, using `almostInter_symm` for the `(B, A)` disjunct of `fromRel`. Neither side's definition assumes anything
  beyond what [KS2] or the note assumes.
* **The translation.**
  * The control system is `P = C.zip D`, and conversely `C = P.map fst`, `D = P.map snd`. Then
    `P.map Prod.swap = D.zip C`.
  * For `X ⊆ [1,n]` and `c < d`, `[d,c] ∩ X` equals `X.filter inDC` (`mem_cIcc_of_lt`).
  * (C3) and (C4) come from `Admissible`.
  * The literal switching agrees with the parity description `SwIn`, via `switchAlong_spec` and `num_swap`. This
    formally justifies the note's sentence in the proof of Lemma 9.1.
* **Linear to cyclic.** `const_of_lin` chains consecutive elements `x < y` to show that `F` has constant parity on
  `A ∪ B`. It uses no cardinality. `altOK_iff_F`, which is `altOK_iff_const`, then turns constant parity into `AltOK`.
  It needs only `(A ∪ B).card % 2 = 0`, taken from `IsPair.card_union`, i.e. `|A ∪ B| = 2k`, and `c_i < d_i`
  (`CS.lt`). The converse is immediate, because linear gaps are gaps (`Or.inl`).
* **What the passage uses.** Besides evenness, the passage uses: elements in `[1,n]` (to identify `cIcc` with `inDC`
  and the ℕ order with the order from `1` to `n`), disjointness (for `switchAlong_spec`), and `c_i < d_i`.
  Independence and the counts in (C4) are not used. So yes: the only cardinality fact used is `|A ∪ B| = 2k`, as the
  note's "as `|A| = |B|`" (l. 370) indicates.

### C. The named input

1. **Faithfulness.** `∀ A B, (XGks n k).Adj A B → χ(XGks − s(A,B)) < χ(XGks)` is [KS2]'s own definition of
   edge-critical, "the removal of any edge decreases the chromatic number" (l. 81–84), applied to [KS2]'s graph. It is
   instantiated at `k ≥ 1`, `n ≥ 2k + 1`, inside the range `k ≥ 1`, `n ≥ 2k` of Theorem 1.1. The paper's alternative
   phrasing, "every proper subgraph has smaller χ", implies this one, so the hypothesis is no stronger than the paper's
   theorem.
2. **The first sentence of Theorem 1.1 is not needed.** The upper bound `χ(XG) ≤ n − 2k + 2` is proved
   (`xg_colorable`). The lower bound comes from `QG ≤ XG − e` and the [KS17] input, as in the note's proof (l. 492).
   Also, `χ(XGks) < ⊤` by `xg_colorable` and `xg_eq`, so the strict inequality is not trivially true.
3. **Vacuity.**
   * The criticality hypothesis is not trivially satisfiable: `XGks n k` has edges for all `k ≥ 1`, `n ≥ 2k + 1`. This
     follows from `almostInter_odd` at `2k + 1`, extended by `almostInter_succ` and carried over by `almostInter_iff`
     and `xg_eq`; or from any interlacing pair with `C = D = []`.
   * The conclusion `QG EK n k = XGks n k` is a non-trivial equality.
   * `KSRec` consists only of inclusions, so it is satisfiable (for example `EK = EB = ∅`, for which the [KS17] input
     fails).
   * Joint satisfiability of `KSRec`, the [KS17] input and the [KS2] input, for the real label family, rests on the
     named inputs. This is unchanged from version 6 and cannot be checked in Lean.
   * Nothing new in `stmt_thm15_ks2` is vacuous.

### D. Documentation

The substance is accurate, and no text in the tree still says that the identification is not formalized. I searched
the whole version 7 tree for "not formali[sz]ed", "read through", "identification" and "not proved here": the only
hits are unrelated items (the RP quadrangulation, `KSRec`, the d = 6, 7 LRAT proofs, and others), all correct. The
wording problems are S1 (the overstatement in `stmt_thm15_ks2`) and nits N1–N6. The axiom-check header is generic and
has no stale count. The record-version sentence in the root docstring ("Record version 7 adds …") is accurate.

### E. Anything else

* **Names and hypotheses.** No unused hypotheses in the new lemmas, and no misleading names. (`XGks` stands for
  Kaiser–Stehlík, and `KS2.num` is namespaced.)
* **Encoding accidents.** None.
  * Truncated subtraction is handled correctly: `1 ≤ c ∧ c ≤ k − 1` is equivalent to `1 ≤ c ∧ c + 1 ≤ k`.
  * The behaviour of `cIcc` outside `[n]` is never used.
  * The `x ∈ A ↔ y ∈ B` form of `Interlacing` is used only for disjoint pairs.
* **Build records.**
  * Development builds 2 and 3: all `rc=0`. Every module's `.out` file is empty, so there were no warnings and no
    `sorry` (the axiom check's output is the only non-empty one).
  * `AxiomsCheck_SGCritAxioms.out` has 71 lines, each listing a subset of `propext`, `Classical.choice`, `Quot.sound`.
    It includes the 4 new lines (`const_of_lin`, `KS2.almostInter_iff`, `xg_eq`, `thm15_ks2`).
  * The root imports `SGCrit.QGXG.Thm15KS2`, so all three new modules are in the default target.
  * See N7 on the clean build.
