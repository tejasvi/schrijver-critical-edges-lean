# Audit 4B: SGCrit version 4, second part (Lemma 6.1 in general, Lemma 6.2 in general position, the example in `SG(12,4)`) against the note, version 3

**This is an independent, read-only review.** It started at 2026-12-23 09:33:54 UTC. The final checksum pass was at
09:44:10 UTC; the review ended and the writing of this report began at 09:46:49 UTC (all times from `date -u`). I did
not write any of the code.

- I ran no `lean`, `lake`, Python or other build tool or script, and downloaded nothing.
- I sent no statement, file content or file name to any external service or web search.
- I changed, moved or deleted no existing file.
- I took Lean's acceptance of the proofs and the recorded compiler output as given.
- I read the note as data only.
- **Shell use.** Besides `cat`, `sed -n`, `grep`, `sha256sum`, `date -u`, `ls`, `wc` and `cmp`, I used `cut`, `find`,
  `sort`, `tr` and shell `for`/`if` loops, all read-only. To compare line ranges of two files I piped `sed -n` into
  `sha256sum`. I also read files with the Read tool.
- **Disclosure: files created.** This report is the only file I created.
- **Request detail.** `AxiomsCheck/SGCritAxioms.lean` has 35 lines. 31 of them are `#print axioms` lines, which is
  presumably what "31 lines" meant.

## Files

I took every checksum at the start of the review (09:35:01 UTC, extended at 09:39:05) and again at 09:44:10 UTC. None
changed. Every Lean file was last modified before the review started:
- the latest are `SGCrit.lean` (09:31:33) and `AxiomsCheck/SGCritAxioms.lean` (09:31:34);
- `Example124.lean` and `Lemma62Gen.lean` were last modified at 09:31:02;
- the README draft was last modified at 09:28:16.

| file | sha256 | use |
|---|---|---|
| `SGCrit/Spec5.lean` (new) | `a1fbed5d1bac67b7f78ce4909b7a57e80194363c0bd8ae6274499a030571ea19` | read in full |
| `SGCrit/Lemma61Gen.lean` (new) | `90974f41f6d6cc6d6b7e532f3188fc2b09a2b3d89682b0946302cb1d23d74174` | read in full |
| `SGCrit/Lemma62Gen.lean` (new) | `7e33a8445d811575e8785ffd42b55746fd90ba32ba6a399550284459cd2a51c9` | read in full |
| `SGCrit/Example124.lean` (new) | `d73d26488ad8996802dd8b26d85c5672fa0dbe0e00d22ddafa5bc1e56f7887ef` | read in full |
| `SGCrit.lean` (changed) | `7b3537fc69b4afe76ca79d029a0928e919f5d814df04f3182980514dbba4755c` | read; compared with v4 |
| `AxiomsCheck/SGCritAxioms.lean` (changed) | `b51071195278994dfd441e55d367adc3e77797011743cbf95f60f1b602d90704` | read; compared with v4 |
| `SGCrit/Spec.lean` | `8afebd3c340c5df6f4e3bda7fb66440d2914005bc6c6111280345d5d9b5c821a` | read in full |
| `SGCrit/Spec2.lean` | `dde249f8c566d788b3ab2d2b44c3f1b40609d195887dacb1ebb07efcf96422e3` | read in full |
| `SGCrit/Spec3.lean` | `811c21fae2c3d12995d3246b4b1a94f68b250b6fac17483f611de4c02ee903c3` | read in full |
| `SGCrit/Lemma61.lean` | `b1cbcb4665220118d6656a6cdc4eaebb136d75f7c2337faf49a51ab7d67feafa` | read in full |
| `SGCrit/Lemma62.lean` | `a03db0667464e235c08dc67156afbde72e09b700984b9c39f9b59e9515cdaa26` | `lemma62_gen`, `lemma62` (lines 451-479) |
| `SGCrit/Lemma51.lean` | `ae041aef51e8a72457cf7fa5b3238ac7b4dd24cfe9296daa772766e1d078b55d` | `colorable_of_assign`, `mem_right`, `sym2_eq_of_special`, `cycPred_ne_cycSucc` |
| `SGCrit/Arc.lean` | `8cb4b083c2c4b50070d2139f4c5a663a0f73d632cc90314aa4f5931cde820d4f` | `fwd_eq`, `fwd_rot`, `rot_of_add`, `mem_rotSet_iff`, `rotV`, `colorable_of_rot`, `Interlacing.rotSet` |
| `SGCrit/Basic.lean` | `c0faea480b33914ae61a5728de6aa7ae08c1c1c90e0151880a8f8a9ea9b1e645` | `cycPred`, `rot`, `rot_cycSucc`, `rot_injective`, `rotSet` |
| `SGCrit/GaleComb.lean` | `ac36cfc9ba928ce5b2195c6daf574da4bc7827968de69eaca09b152474005674` | signature of `interlacing_of_alt` |
| `SGCrit/FromBU.lean` | `7a46684213039f0bb2a131584d203fe144cc891120b851b14e2a98bd9c2579f7` | `schrijver_BU` |
| `SGCrit/Spec4.lean` | `135a5190535ae37c0240e2437fa63aa8d045c84548a5dbf11ef7224c6f8ef1ee` | `BorsukGraphBound` |
| `SGCrit/Example.lean` | `8551a9f7a39aa7c49ec1843ebcde668d76fb5307bf0d7788dbd047942c505214` | read (coverage of Section 7) |
| `SGCrit/Arc6.lean` | `3be40b7811574b86d438e1437861e087bc030d011381d1991ed3ad7cf78eed67` | `cmp`, sha, greps |
| `SGCrit/BorsukHom.lean` | `2a07bd892f3b46b60fc8bf1af7bbb67b1ab0c0d0fe8b7a4a7e83487cd5a27764` | `cmp`, sha, greps |
| `SGCrit/Colouring.lean` | `7d27cb579454ffc1c3517a5d2ec1f0f440942b94a1e9238254759f9e5a30ed9d` | `cmp`, sha, greps |
| `SGCrit/Count.lean` | `b5eb1b2f14eeae882804dc397cb001a60540a340ad912d52463963b4a9a4b44d` | `cmp`, sha, greps |
| `SGCrit/Five.lean` | `cee3d8860faa2e2f8c6db4e4274bfd936ec9c57b30c5ac16d07a1e319b989698` | `cmp`, sha, greps |
| `SGCrit/Gale.lean` | `d08ac8c532838c72f5b3f808f005ff8702da26c8501c161f89dd7c5c5c0e1765` | `cmp`, sha, greps |
| `SGCrit/GaleSign.lean` | `b5c70692d2ad64677e1464351898e1cec1c2f38145ef6bc3066df896c63ccddc` | `cmp`, sha, greps |
| `SGCrit/Key.lean` | `3ed48d628b34b8d97783779bd0792057343a4e58bb55c33d427a1ebaed93a484` | `cmp`, sha, greps |
| `SGCrit/Main.lean` | `bd858153d03c6ae8b1d9dfb7991ad18e226213dbe5f18ce762978e92149539c6` | `cmp`, sha, greps |
| `SGCrit/Six.lean` | `4d45b3b99b968eca0bcc41f25565455a88bb93d83f20afa954ab2d1b551ce55e` | `cmp`, sha, greps |
| `SGCrit/SixA.lean` | `de0a9878df8889e92cf256caf45a7cfd1a1360096919a9a2a39cca4d11e42297` | `cmp`, sha, greps |
| `SGCrit/SixB.lean` | `9794fdb99122d1e9ca18c8213be75949ff693b2f5946b36422148374bff5ead8` | `cmp`, sha, greps |
| `SGCrit/SixC.lean` | `80ab747a974e6ec7fb36fb15713e186fafb75aeb35add63ea13630eec7ee504e` | `cmp`, sha, greps |
| `SGCrit/SixD.lean` | `269c4172979b6b5fb74f76d056603f99885fc0778d469f1297706718439c6b77` | `cmp`, sha, greps |
| `SGCrit/SixE.lean` | `fac739510ddcf8e85758a59dfc7b180214397992f5a2931a5811db01f5d04dca` | `cmp`, sha, greps |
| `SGCrit/SixTools.lean` | `9e38fb587e58c98e8ac526c7675b5a473b9be270d9347b54a494ce96377285d4` | `cmp`, sha, greps |
| `SGCrit/Special.lean` | `0002e999fc15cedda6cdfc2fff9979f4a4d4ada53954713154770fd562b65bfd` | `cmp`, sha, greps |
| `SGCrit/Structure.lean` | `8fc4419e758fb7cb3c43d2cdf07168ce61f143b7465851f192eee3c531f97b8c` | `cmp`, sha, greps |
| `lakefile.toml` | `ff95dab9ba60dcfad1a263599a4efac3c0843c873a8d57f5156a9c959e383ce4` | `cmp` |
| `lean-toolchain` | `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c` | `cmp` |
| note `main.tex` (v3) | `be3afb131986a3a2e08c76cb11b26c86a4bbe357c69c785b566fe30f27f6d30c` | matches README:14; lines 72-112, 113-130, 191-262, 263-276 |
| README v5 draft | `04db4409b9e8756375a534382484fc2dae99d2d1dec648cd4ba866eb62e4e0d9` | read in full |
| v4 release `README.md` | `a9ab34989a46cd85ea61cd24ca70c2ae74e7325051a142710fc4f20ea72bc535` | comparison base (opening, "Not formalised", Building) |
| v4 release `SHA256SUMS` | `0709d0fa6316f140bdd513e697c5bd2027caadb8d6f6847cc96fcf2e254b44ee` | its `lean/` tree was the base of the `cmp` |
| dev build `out_t31d1/RESULTS.txt` | `4f779f99793abff03c7040f63e6fa70f7fc6a96505c3e050480d95b7c641d013` | read, with `.out` files |
| dev build `out_t31d2/RESULTS.txt` | `d7cdace1e5907a1fe1b982c21111d520189e0aa90fc8ff93b3dd14eb3e74b175` | read, with `.out` files and the built source copy |
| dev build `out_t31d3/RESULTS.txt` | `f0d8390904807542bf3d3b31d3730a5d02e1689b5633c8ea5e0418b0991d04bd` | read, with `.out` files |
| dev build `out_t31d4/RESULTS.txt` | `80b66ccdd3ef1299e3aed105f29dd75519ed9474287f31e228c29837910340e6` | read, with `.out` files |
| clean build `out_t31c1/RESULTS.txt` | `86e30574f8cf4d00200fffc648935437b038924c7230cf5c8e675ae559ec0487` | read, with all 36 `.out` files, two `.time` command lines and the built source copy |
| clean build `AxiomsCheck_SGCritAxioms.out` | `464495215777b6eeff6d032337cdbac5343ce02a9fcd08de2e0ff6d04918ed2a` | read (31 lines) |
| previous audit (first part of version 4, the copy before its release edits) | `aaef840fb42dba07f650012de1dfd624a5368c345ef9511eddcf8e6274daa8d0` | format model |

## Method

1. **Note.** I read the definitions of `D`, special vertices and special edges in Section 2 (`main.tex`:74, 88) and
   the setting of Section 5 (:193), including the separator fact and the definition of a run (:204).
   - Section 6: Lemma 6.1 with its proof (:217-223), Lemma 6.2 with its proof (:227-237), and the runs `(2,2)`
     case of Theorem 1.3.
   - Section 7: both paragraphs, "The basic colouring by maxima" and "Interlacing edges" (:265-274).
2. **Statements.** I compared `Spec5.lean` with the note clause by clause, and with `stmt_lemma61` and `stmt_lemma62`
   (`Spec3.lean`). I translated every set of the example to 0-based numbering by hand and checked each listed
   vertex `U` by hand.
3. **Proofs.** I read the four new files as mathematical arguments and redid the counting step, the rotation
   arithmetic and the reduction to 70 subsets.
   - I checked by `sed -n | sha256sum` that the reused parts of `Lemma61Gen.lean` are byte-identical to
     `Lemma61.lean`.
   - I read the signatures of every lemma that the new files use.
4. **Unchanged files.** `cmp` shows that 30 modules, `lakefile.toml` and `lean-toolchain` are byte-identical to the
   files of the first part of version 4, as frozen before the two parts were combined (that folder was not
   published).
   - The root module adds two imports (`Lemma61Gen`, `Example124`; `Lemma62Gen` comes in through `Example124`) and
     one docstring paragraph.
   - The axiom check adds six lines: `lemma61_gen`, `lemma61_gen_critical`, `lemma62_general`,
     `lemma62_general_critical`, `example124` and `example124_critical`.
5. **Greps.**
   - I grepped all 36 Lean files for `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, `unsafe`, `implemented_by`,
     `extern`, `partial`, `decreasing_by`, `ofReduceBool`, `trustCompiler` and `set_option`.
   - I grepped the four new files for `macro`, `elab`, `syntax`, `notation`, `instance`, attributes and `variable`,
     and for licence, attribution or URL text.
   - I grepped the README and the Lean files for the wording rules.
6. **README.** I read the draft in full and compared its opening, "Not formalised" and Building sections with the v4
   release README.
7. **Build provenance.** I matched the sha of every current file against the build records (section D).

## Answers to the questions

### A. Statement faithfulness

**`Lemma61Hyp` (Spec5.lean:23-33) and `stmt_lemma61_gen` against Lemma 6.1 (`main.tex`:217-219).** They are
faithful. The note's hypotheses imply `Lemma61Hyp` with `ι = {1, …, m}`, so `stmt_lemma61_gen` implies the note's
lemma, and it is slightly more general (finding 3).

Clause by clause:
- **:24, the edge.** `(SG n k).Adj V W` is "VW is an edge of `SG(n,k)`" (the setting of Sections 5-6). No regularity
  or interlacing is assumed, and Lemma 6.1 assumes none.
- **:25, the special edges and their ends.** `e_i` is the ordered pair `(Z i, Y i)` with
  `IsSpecialPair k V W (Z i) (Y i)`: two disjoint independent `k`-subsets of `V ∪ W`. These are the note's two ends
  of a special edge (:88). The note's "`Z_i` an end of `e_i`, `Y_i` the other end" is exactly this ordering.
- **:26, distinctness.** `(Z i = Z j ∨ Z i = Y j) → i = j`.
  - This follows from the note's listing of distinct special edges, because a special vertex lies in at most one
    special edge (:88). The note's proof uses this (":the vertices `Z_i` with `c_i = c` pairwise intersect").
- **:27-28, coverage.** Every special edge, in either orientation, is `{V, W}` or some `e_i`. This is "the special
  edges other than `{V, W}`" (coverage).
  - Lean does not require `e_i ≠ {V, W}`. A family that also contains `{V, W}` is allowed, and then `V` or `W`
    receives a colour `c_i`. The colouring stays proper on `SG − VW`, and Lean proves it.
  - So this is a harmless generalisation, flagged for `stmt_lemma51` and `stmt_lemma61` but not here (finding 3).
- **:29, `c_i ∈ D`.** `col i ∉ V ∧ col i ∉ W`.
- **:30, `c_i − 1, c_i + 1 ∈ Y_i`.** `c_i − 1 ∈ Y_i` is written `∀ x, cycSucc x = col i → x ∈ Y i`. This is correct
  because `cycSucc` is a bijection of `Fin n` (`cycSucc_cycPred`), so exactly one such `x` exists. `c_i + 1 ∈ Y_i`
  is `cycSucc (col i) ∈ Y i`.
- **:31-33, the counting hypothesis.**
  - `T : Finset (Fin n)` with `2 ≤ T.card` is "at least two distinct elements".
  - `T ⊆ {c_1, …, c_m}` is implied by `∀ c ∈ T, col (sel c) = c`.
  - `sel : Fin n → ι` ranges over every choice `i(c)`: only its values on `T` are read, and since `ι` is nonempty
    whenever such a `T` exists, every choice on `T` extends.
  - The filtered set is `{x : x ∈ Y_{sel c} ∀ c ∈ T, x ∉ N(T)}`. `N(T)` is encoded by `cycSucc x ≠ c` (`x ≠ c − 1`)
    and `x ≠ cycSucc c` (`x ≠ c + 1`). Since every `Y_i ⊆ V ∪ W`, filtering over all of `Fin n` changes nothing.
  - `.card < k - T.card`: for `|T| ≥ k` the natural subtraction gives `0`, and "fewer than `k − |T| ≤ 0`" is false
    in the note too. So truncation matches the note.
- **Degenerate cases.**
  - `ι` empty: then `{V, W}` is the only special edge, and the statement is the basic colouring, which is true.
  - `k = 0`: there is no edge. `n < 2k`: there is no edge.
- **Conclusions.**
  - `stmt_lemma61_gen` (:37-39) gives the proper `(n − 2k + 1)`-colouring of `SG(n,k) − VW` with no named input.
    This is the content of the note's proof.
  - `stmt_lemma61_gen_critical` (:43-45) adds `premise_LS n k` and concludes `IsCriticalEdge`, which is the note's
    "VW is critical", which uses `χ(SG(n,k)) = d + 2`.
  - Both are `def … : Prop`; the input is a hypothesis.

**`stmt_lemma62_general` and its critical form (Spec5.lean:52-68) against Lemma 6.2 (`main.tex`:227-229).** They are
equivalent to the lemma, with `n = 2k + 4` (`D` has four elements).
- **The runs.** `∀ x, x ∉ V ∪ W ↔ x ∈ {a, a+1, b, b+1}` says that `D = {a, a+1, b, b+1}`.
  - Since `|D| = 4`, the four elements are distinct. The proof derives `b ≠ a`, `b ≠ a+1` and `b+1 ≠ a` from this
    (Lemma62Gen.lean:34-54).
- **The component sizes.**
  - The component from `a + 2` to `b − 1` has `fwd (a+1) b − 1` elements.
  - The component `P` from `b + 2` to `a − 1`, the one "ending at `a − 1`", has `fwd (b+1) a − 1` elements.
  - I checked both counts with `fwd x y = (y − x) mod n`, including truncation: when a component is empty the value
    is `0` in both cases.
- **The parity and size conditions.** "Both components even" is :56 (the two conditions are redundant, since the
  sizes add up to `2k`). "`P` has at least four elements" is `4 ≤ fwd (cycSucc b) a − 1`.
- **`2 ≤ fwd (cycSucc a) b` is implied by "two runs", so it is not an extra hypothesis.**
  - Given the set equation, `fwd (a+1) b ≤ 1` means that `b = a + 1`, which `|D| = 4` excludes, or `b = a + 2`. In
    the second case `D = {a, …, a+3}` is a single run, so `{a, a+1}` and `{b, b+1}` are not runs (:204).
  - So the note's hypothesis implies it. Conversely, it and `4 ≤ |P|` separate the two runs on both sides, so the
    Lean hypotheses imply the note's.
  - It is needed in Lean. Without it, `b = a + 2` satisfies the other hypotheses for `k ≥ 2` (first size `0`, which is
    even; `|P| = 2k ≥ 4`), and the statement would cover runs `(4)`, which is not the lemma.
  - The docstring (:50, "the first is nonempty") lists it as a separate condition, and the README omits it
    (finding 4).
- **No extra condition on `k`.** None is needed: the hypotheses force `2k ≥ 2 + 4`.
- **Conclusions.** The colouring form has no named input. The critical form adds `premise_LS (2k+4) k`, which is the
  note's use of `χ = 6`.

**`stmt_example124` and `stmt_example124_critical` (Spec5.lean:70-103) against Section 7, "Interlacing edges"
(`main.tex`:273-274).** They are faithful to the paragraph's checkable claims. All translations are correct:

| object | note (1-based) | Lean (0-based) |
|---|---|---|
| `V` (`ex124V`) | `{1,3,7,9}` | `{0,2,6,8}` |
| `W` (`ex124W`) | `{2,4,8,10}` | `{1,3,7,9}` |
| `X` (`ex124X`) | `{1,3,8,10}` | `{0,2,7,9}` |
| `Y` (`ex124Y`) | `{2,4,7,9}` | `{1,3,6,8}` |
| `D` (`ex124D`) | `{5,6,11,12}` | `{4,5,10,11}` |
| `a`, `b` of Lemma 6.2 | `5`, `11` | `4`, `10` |
| `U` for `Z = Y`, `c = 5, 6, 11, 12` | `{1,3,5,8}`, `{1,3,6,8}`, `{1,3,8,11}`, `{3,8,10,12}` | `{0,2,4,7}`, `{0,2,5,7}`, `{0,2,7,10}`, `{2,7,9,11}` (Example124.lean:94-101) |
| `U` for `Z = X`, `c = 5, 6, 11, 12` | `{2,5,7,9}`, `{2,4,6,9}`, `{2,4,7,11}`, `{2,4,7,12}` | `{1,4,6,8}`, `{1,3,5,8}`, `{1,3,6,10}`, `{1,3,6,11}` (Example124.lean:82-89) |

- **Hand check of the `U`.** Each listed `U` is an independent 4-subset of `C_12`, disjoint from its `Z`, with
  `U ∩ D = {c}`. Each Lean witness is paired with the right `c` (`rintro Z (rfl | rfl)` takes `Z = X` first).
- **The clauses of `stmt_example124`.**
  - Adjacency; interlacing (the elements of `V ∪ W` in order, 0,1,2,3,6,7,8,9, alternate `V`, `W`).
  - `¬ IsRegular V`, since `{3,4,5}` misses `V` (note numbering `{4,5,6}`), and `¬ IsRegular W`, since `{4,5,6}`
    misses `W`.
  - `D` exactly; `{X, Y}` special; uniqueness of the special edges in all four orientations.
  - The blocking clause (:97) and 5-colourability (:98).
- **Hand check of uniqueness.** The components are `{1,2,3,4}` and `{7,8,9,10}`, both with `σ = 0`, so the only
  flips give `{V, W}` and `{X, Y}`.
- **Hand check of the Lemma 6.2 data.** With `a = 5`: `a − 1 = 4 ∈ W`, `Y = (W ∩ P) ∪ (V ∩ Q)`,
  `S* = {1,4,8,10}` and `U_a = {2,5,7,9}` are as the note says. These two vertices are not stated in Lean.
- **The blocking clause is existential.** The listed `U` appear only in the proof (finding 5).
- **Not formalised.** The paragraph's inference "so neither `X` nor `Y` can be recoloured" (that is, no basic colouring
  with recoloured special vertices works) and the remark on Lemma 5.1's second hypothesis. The docstring states the
  inference in parentheses (:87-88), and the README's "Not formalised" list does not mention either (finding 1).
- **`stmt_example124_critical`.** It is `BorsukGraphBound → IsCriticalEdge`, the note's "VW is critical by
  Lemma 6.2", with the record's single named input.

### B. Soundness and hygiene

**Greps.**
- None of `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, `unsafe`, `implemented_by`, `extern`, `partial`,
  `decreasing_by`, `ofReduceBool` or `trustCompiler` occurs in the 36 Lean files. The only case-insensitive hit is the
  comment "Axiom check" (SGCritAxioms.lean:3).
- The only `set_option`s are the five `maxHeartbeats 1000000` of the unchanged files SixC.lean and SixD.lean.
- The new files have no macro, syntax, notation, instance, attribute or `variable`.
- The clean rebuild's 31 axiom lines are all exactly `[propext, Classical.choice, Quot.sound]`. This includes the
  six new declarations, so `decide +kernel` introduced neither `Lean.ofReduceBool` nor `Lean.trustCompiler`.

**Lemma61Gen: the general counting step (lines 78-121).** It is correct.
- `T` is `U ∩ D` (the filter of `U` by `∉ V ∪ W`), and `|T| ≥ 2` holds because `x0 ≠ x1` both lie in `T`.
- For `c ∈ T`, `sel c` is a blocking index chosen by `Classical.choose`, so `col (sel c) = c` and `U` is disjoint from
  `Z (sel c)`.
- Every `y ∈ U ∖ T` lies in `V ∪ W`, hence in `Y (sel c)` (`IsSpecialPair.mem_right`, since `Z_i ∪ Y_i = V ∪ W`),
  and is not next to any `c ∈ T ⊆ U` (independence of `U`).
- So `k − |T| = |U ∖ T|` (`card_sdiff_of_subset`) is at most the size of the filtered set, which is `< k − |T|` by
  :31-33. This is a contradiction, and it is exactly the note's argument (:221).

**Lemma61Gen: the reused two-colour parts still fit.** The checksums of the line ranges show:
- lines 19-77 (the setup and the `|T| = 1` case) are byte-identical to Lemma61.lean:53-111;
- lines 122-198 (`colorable_of_assign` with `col61`, the range of the colours, and properness) are byte-identical to
  Lemma61.lean:155-231.

They fit because neither part used the two-colour hypothesis `hcol`; only the replaced `|T| = 2` branch did. Line 18
destructures the seven conjuncts of `Lemma61Hyp` in the right order. The `|T| = 1` case is the Lemma 5.1 count
`k − 1 ≤ k − 2` with `c ± 1 ∈ Y_{i0}` distinct (`n ≥ 3`). `lemma61_gen_critical` is the usual
`chromaticNumber_le` / `premise_LS` glue.

**Lemma62Gen: the rotation argument.** It is correct.
- **The rotation.** With `r = n − a`, `rot r a = 0` and `rot r (a+1) = 1`. Let `b' = (b − a) mod n`. Then
  `b' ∉ {0, 1}` and `b' + 1 ≠ n` follow from the distinctness of the elements of `D`, so `rot r (b+1) = b' + 1`.
- **The distances.** `fwd_rot` and `fwd_eq` give `fwd (a+1) b = b' − 1` and `fwd (b+1) a = n − b' − 1`. The four
  hypotheses become `3 ≤ b'`, `(b' − 2)` even, `(n − b' − 2)` even and `4 ≤ n − b' − 2`, which are exactly those of
  `stmt_lemma62` (Spec3.lean:70).
- **The set `D`.** The `D`-equation transfers by `mem_rotSet_iff` and `rot (n−r) x = y ↔ x = rot r y`
  (`rot_of_add` twice).
- **Pull-back.** `rotV_adj` and `Interlacing.rotSet` move adjacency and interlacing, and `colorable_of_rot` pulls the
  5-colouring back.
- **The critical form.** It uses `2k + 4 − 2k + 1 = 5`.

**Example124: `decide +kernel` and the reduction to 70 subsets.** Both are correct.
- **`decide +kernel`.** It is used 34 times. It has the kernel evaluate the `Decidable` instance, with no compiled
  code, so the trust base is the kernel; this is confirmed by the axiom output. The two vertex proofs in
  Spec5.lean:71, 74 use plain `decide`.
- **The reduction to 70 subsets.** A special pair `(X', Y')` has `X' ∈ powersetCard 4 (V ∪ W)`.
  - `Y' = (V ∪ W) ∖ X'` follows from `Y' ⊆ (V ∪ W) ∖ X'` and `|(V ∪ W) ∖ X'| = 8 − 4 ≤ |Y'|`
    (`eq_of_subset_of_card_le`).
  - So `key` (lines 66-73), a kernel check over all `C(8,4) = 70` subsets `S` with both `S` and its complement
    independent, covers every special pair.
- **Interlacing.** It is `interlacing_of_alt` (audited in v4) applied to the increasing sequence `0,1,2,3,6,7,8,9`,
  whose parity classes are `V` and `W`.
- **The 5-colouring.** It is `lemma62_general` with `(a, b) = (4, 10)` and four arithmetic facts:
  - `fwd 5 10 = 5 ≥ 2`, `5 − 1` even;
  - `fwd 11 4 = 5`, `5 − 1` even and `≥ 4`.
- **Criticality.** It is `schrijver_BU hBU 12 4` (`1 ≤ 4`, `8 ≤ 12`) followed by `lemma62_general_critical`.

**Copying.**
- Nothing looks copied. The new files use Mathlib only through named lemmas (`Finset.card_sdiff_of_subset`,
  `Finset.eq_of_subset_of_card_le`, `Finset.mem_powersetCard`, `Finset.card_le_three`,
  `SimpleGraph.chromaticNumber_le_iff_colorable`, …) and the project's own lemmas.
- They carry no licence header, attribution, URL or foreign naming convention, and their style matches versions 1-4.

### C. README v5

- **Statements.** The new section (README:114-139) matches `Spec5.lean` on the whole, with these precision issues:
  - the coverage of `{V, W}` among the `e_i` (README:121-126, finding 3);
  - the hypothesis `2 ≤ fwd (a+1) b` (README:127-133, finding 4);
  - the listed `U` (README:137-138, finding 5);
  - the remark that the criticality forms "also hold under the Borsuk graph bound alone" (README:116-117,
    finding 2): no declaration states this for the two lemmas.
- **Opening and history (README:3-21).**
  - The opening is accurate. "The files of versions 1-4 are unchanged, except the root module and the axiom check"
    is true by `cmp`.
  - I found no stale v4 text: the "Lemma 6.1 with more than two colours, and Lemma 6.2 in general position" clause
    was removed from "Not formalised", and the SG(12,4) clause was rewritten.
- **Proof sketch (README:243-253).** It matches the code, including the 70 subsets.
- **"Not formalised" (README:255-261).** It is present and updated for v5, but incomplete for Section 7 (finding 1).
- **Axiom list (README:141-147).** It names the 31 declarations in the order of the axiom check and of the recorded
  output.
- **Wording.**
  - "With no named input", "under `premise_LS`" and "under the Borsuk graph bound" are used throughout.
  - None of the framing words excluded by the wording rules occurs in the README or in any Lean file.
  - `lake build` occurs only as a suggested command (README:268), and the README says that the recorded build did
    not use `lake`.

### D. Build provenance

| current file (sha prefix) | development rounds | clean rebuild `out_t31c1` |
|---|---|---|
| `Spec5` (`a1fbed5d`) | `out_t31d3`, rc 0, no output. Earlier versions: `out_t31d1` rc 1 (`2c45157d`, no `Decidable CycIndep`); `out_t31d2` rc 0 (`d0fb3a94`, which differs only in the names `stmt_lemma62_gen*` and the header) | rc 0, no output |
| `Lemma61Gen` (`90974f41`) | `out_t31d2`, rc 0, no output, against Spec5 `d0fb3a94`, whose lines 13-46 (all of Lemma 6.1) are byte-identical to the current ones | rc 0, no output |
| `Lemma62Gen` (`7e33a844`) | `out_t31d4`, rc 0, no output. Earlier: `out_t31d2` rc 1 (name clash with the v3 `SGCrit.lemma62_gen`); `out_t31d3` rc 0 with an unused-simp-argument warning (`d3f60b33`) | rc 0, no output |
| `Example124` (`d73d2648`) | `out_t31d4`, rc 0, no output. Earlier: `out_t31d3` rc 1 (`30b41034`, no `Decidable Interlacing`) | rc 0, no output |
| `SGCrit.lean`, `AxiomsCheck` | not compiled in a development round | rc 0; 31 axiom lines, all standard |

- **The current `Spec5.lean` was compiled in `out_t31d3`, not `out_t31d2`** as the review request says. The current
  `Lemma61Gen.lean` was compiled in the development rounds only against the earlier Spec5. The difference does not
  touch Lemma 6.1, and the clean rebuild settles it.
- **Clean rebuild `out_t31c1`.**
  - It ran 09:33:35-09:36:51 UTC: Lean v4.35.0, `-DautoImplicit=false -DrelaxedAutoImplicit=false`, and a fresh
    object directory.
  - It compiled all 36 files in 23 waves, every one with rc 0. 35 `.out` files are empty, and the axiom output has
    31 standard lines.
  - All 36 shas in its `RESULTS.txt` match the current files, and its built source copy is `cmp`-identical to the tree (36/36).
  - It is the release record (finding 7).

## Findings

**1. SHOULD-FIX. README:255-261 ("Not formalised") and Spec5.lean:87-88: the unformalised parts of the SG(12,4)
paragraph are not declared.**
- *Problem.*
  - The list excludes "the example in `SG(12,4)`" from the unformalised items without qualification. The note's point
    in that paragraph, however, is the inference drawn from the vertices `U`: no colouring in which every vertex meeting
    `D` gets a colour from `U ∩ D` can recolour `X` or `Y`, so "basic colourings alone cannot handle all interlacing
    edges whose ends are both non-regular". That inference is not formalised. Lean proves only the existence of the
    `U`.
  - Also not formalised: the remark that the second hypothesis of Lemma 5.1 fails, the vertices `S*` and `U_a` named
    there, and the opening sentences on the status of [ST20, Conjecture 1].
  - The docstring of `stmt_example124` states the inference in parentheses ("so neither `X` nor `Y` can be
    recoloured …") as if it were part of the statement.
  - Since version 1, the list has also omitted the first paragraph of Section 7 ("The basic colouring by maxima").
    `SGCrit/Example.lean` checks only `Z_e` and `c_e` of Example 2.2.
  - The clause "except the example in `SG(12,4)` (the `SG(18,6)` example, …, and the colouring of `SG(12,4) − VW`
    found by a SAT solver)" is also hard to parse.
- *Fix (README only, no rebuild).* Replace the last clause of README:258-261 with: "…; in Section 7, the discussion of
  the basic colouring by maxima, and, in the paragraph "Interlacing edges", the status of Conjecture 1 of Simonyi
  and Tardos, the conclusion drawn from the vertices `U` (that neither `X` nor `Y` can be recoloured, so that no
  basic colouring works for this edge), the remark on the second hypothesis of Lemma 5.1, and the vertices `S*` and
  `U_a`; and the computations reported in the abstract and in Section 7 (the `SG(18,6)` example, the checks for
  `n ≤ 27`, the SAT runs, and the colouring of `SG(12,4) − VW` found by a SAT solver)."
  - In the example bullet (README:134-139), add: "The conclusion that the note draws from these vertices is not
    formalised."
  - Optional, and only if `Spec5.lean` is rebuilt anyway: at Spec5.lean:87-88, write "(from which the note concludes,
    without Lean proof, that neither `X` nor `Y` can be recoloured …)".

**2. NIT. README:116-117: "With `schrijver_BU`, the criticality forms below also hold under the Borsuk graph bound
alone."**
- *Problem.* This is true. An edge of `SG(n,k)` forces `1 ≤ k` and `2k ≤ n`, so `schrijver_BU` supplies
  `premise_LS n k`. But only the example has such a declaration (`example124_critical`). For `lemma61_gen_critical` and
  `lemma62_general_critical` none exists, unlike `critical_BU`, `thm12_BU` and `thm13_BU` of version 4. In the Results
  section a reader will look for one.
- *Fix.* "Combined with `schrijver_BU` (an edge of `SG(n,k)` forces `n ≥ 2k ≥ 2`), the criticality forms of the two
  lemmas also follow from the Borsuk graph bound alone; this combination is not stated as a separate declaration.
  For the example it is `example124_critical`." Two three-line corollaries would also do, but they would need a
  rebuild.

**3. NIT. Spec5.lean:15-18 and README:121-126: a harmless generalisation of Lemma 6.1 is not flagged.**
- *Problem.* README:122 says "the special edges `e_i = {Z_i, Y_i}` other than `{V, W}`", and the docstring does not
  mention `{V, W}`. But `Lemma61Hyp` (:25-28) allows `{V, W}` among the `e_i`.
  - The statement is still at least as strong as the note's (section A). The same point is flagged for `stmt_lemma51`
    (README:59-61) and `stmt_lemma61` (Spec3.lean:46-47).
  - The encoding of "distinct" (:26) is also not explained in Spec5.
- *Fix.* At README:125-126 and Spec5.lean:17-18, add: "the `e_i` may include `{V, W}`, which slightly generalises the
  lemma; "distinct" says that `Z_i = Z_j` or `Z_i = Y_j` forces `i = j`." The docstring part is optional (it
  needs a rebuild).

**4. NIT. Spec5.lean:47-51, 56 and README:127-133: the hypothesis `2 ≤ fwd (cycSucc a) b` is not explained.**
- *Problem.*
  - The docstring lists "the first is nonempty" as a further condition, after already saying that `D` "consists of the
    two runs". The README does not mention the hypothesis at all.
  - It is part of "two runs": it excludes `b = a + 2`, a single run of four (section A). The bound on `P` separates
    the other side.
  - A reader comparing the README with the Lean statement finds one hypothesis more.
- *Fix.* README:129-130: "`D = {a, a+1, b, b+1}` with `fwd (a+1) b ≥ 2` (with the bound on `P`, this says that
  `{a, a+1}` and `{b, b+1}` are two separate runs; it excludes `b = a + 2`)". If Spec5 is rebuilt, add the same
  remark at :50.

**5. NIT. README:137-138: "the vertex `U` listed in the note is disjoint from `Z`".**
- *Problem.* `stmt_example124` (Spec5.lean:97) only asserts that some such `U` exists. The listed vertices are the
  witnesses of the proof (Example124.lean:82-101). This is accurate about the proof, but a reader checking the
  statement will not find them.
- *Fix.* "for each end `Z` and each `c ∈ D` some vertex `U` disjoint from `Z` has `U ∩ D = {c}` (the proof uses the
  eight vertices listed in the note)".

**6. NIT. The names: `SGCrit.lemma62_gen` (Lemma62.lean:452, version 3) and `lemma62_general` (second part of version 4).**
- *Problem.* `lemma61_gen` is Lemma 6.1 as stated in the note. The parallel name `lemma62_gen` is the version 3
  rotated form, with `n = 2k + 4` as a hypothesis. The general-position lemma is `lemma62_general`; this name was
  forced by a clash in `out_t31d2`. A reader may take `lemma62_gen` for the general lemma.
- *Fix.* No renaming (it would touch frozen files). Add to the `Lemma62Gen.lean` bullet of the README (README:249-250),
  and optionally to the module header: "(not to be confused with `SGCrit.lemma62_gen` of `SGCrit/Lemma62.lean`, the
  rotated form with `n = 2k + 4` as a hypothesis)".

**7. NIT (process). README:263-273: the build record and waves must come from the clean rebuild `out_t31c1`.**
- *Problem.* The development rounds failed on earlier versions (`out_t31d1`: all four rc 1; `out_t31d2`: Lemma62Gen
  and Example124 rc 1; `out_t31d3`: Example124 rc 1, and a warning in Lemma62Gen). They never compiled the root
  module or the axiom check. "With no errors and no warnings" is supported only by `out_t31c1`.
- *Fix.*
  - Package `out_t31c1` as `build_final/`: 36 `.out` files and `RESULTS.txt` (`86e30574…`), with axiom output
    `464495215777…`.
  - Write its 23 waves into `lean/BUILD_ORDER.txt` and `__WAVES__`:
    - 1: Spec, GaleSign
    - 2: Basic, Spec2
    - 3: Structure, Spec3
    - 4: Count, Spec4
    - 5: Key, Spec5
    - 6: Special
    - 7: Colouring, Example
    - 8: Main
    - 9: Lemma51
    - 10: Arc, Lemma61
    - 11: Five, GaleComb, Lemma61Gen
    - 12: Arc6, Gale
    - 13: Six, Lemma62, BorsukHom
    - 14: SixTools, Lemma62Gen
    - 15: SixA
    - 16: SixB
    - 17: SixC
    - 18: SixD
    - 19: SixE
    - 20: FromBU
    - 21: Example124
    - 22: SGCrit
    - 23: AxiomsCheck/SGCritAxioms
  - I checked that this order respects every import of the new files: `Spec5 ← Spec4`;
    `Lemma61Gen ← Spec5, Lemma61`; `Lemma62Gen ← Spec5, Lemma62, Arc`; `Example124 ← Lemma62Gen, FromBU`.
  - A `VERIFICATION.md` count, if any, is 36 Lean files and 31 `#print axioms` lines.

**8. NIT (cosmetic). Lines over 120 characters: README:5, Lemma62Gen.lean:8 and Lemma62Gen.lean:45.**
- *Problem.* The rest of the README and of the Lean files wraps at 120 characters.
- *Fix.* Rewrap README:5. Leave the Lean lines unless the file is rebuilt for another reason.

## Verdict

**SOUND WITH FIXES.**

- **Statements.**
  - `Lemma61Hyp` with `stmt_lemma61_gen` is Lemma 6.1 as stated in the note, for any number of colours:
    - the quantification over sets `T` with `|T| ≥ 2` and over every choice `i(c)`;
    - `N(T)` with the `cycSucc` encoding of `c − 1`;
    - "fewer than `k − |T|`", where natural subtraction is harmless;
    - the ends `Z_i`/`Y_i`;
    - the colouring form with no named input and the critical form under `premise_LS n k`.

    It is slightly more general, since `{V, W}` may be among the `e_i`.
  - `stmt_lemma62_general` is equivalent to Lemma 6.2. `2 ≤ fwd (cycSucc a) b` is implied by "two runs" and is not an
    extra hypothesis.
  - `stmt_example124` matches the example's checkable claims, and every set and every listed `U` is translated
    correctly. `stmt_example124_critical` has the single named input `BorsukGraphBound`.
  - Nothing is vacuous.
- **Proofs.**
  - The general counting step is the note's.
  - The reused two-colour parts are byte-identical and do not depend on the two-colour hypothesis.
  - The rotation arithmetic is right.
  - The reduction to the 70 subsets is complete, and `decide +kernel` stays within the kernel.
  - There is no `sorry`, `admit`, `axiom`, `native_decide` or new `set_option`, and the axioms are the standard three.
  - Nothing looks copied.
  - The clean rebuild `out_t31c1` compiled exactly the current 36 files with no output other than the 31 axiom lines.
- **Fixes.** Counts by class: **BLOCKING 0, SHOULD-FIX 1, NIT 7.**
  - None concerns the soundness or faithfulness of the Lean statements.
  - Finding 1 (the README's "Not formalised" list and the SG(12,4) inference) should be fixed before release. It is a
    README-only change.
  - The others are documentation or process nits.
