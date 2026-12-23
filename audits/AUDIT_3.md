# Audit 3: SGCrit version 3 (Theorem 1.3, Lemmas 6.1 and 6.2) against the note, version 3

**This is an independent, read-only review.** It started at 2026-12-23 06:58:46 UTC and this report was written at
2026-12-23 07:15:15 UTC (both times from `date -u`). I did not write any of the code.

- I ran no `lean`, `lake`, Python or other build tool or script, and downloaded nothing.
- I sent no statement, file content or file name to any external service.
- I changed, moved or deleted no existing file.
- I took Lean's acceptance of the proofs and the recorded compiler output as given.
- **Disclosure: other files created.** The review request allows one new file. Besides this report, the reviewer
  created two scratch files outside the project (one of them by mistake). Neither touches the project or the release
  material, and neither was deleted, because the review request forbids deleting files.

## Files

I took every checksum at the start of the review and again just before writing. None changed. Every file was last
modified before the review started; the latest is `SGCrit/Lemma62.lean`, at 06:57:56 UTC.

| file | sha256 | use |
|---|---|---|
| note v3, `main.tex` | `be3afb131986a3a2e08c76cb11b26c86a4bbe357c69c785b566fe30f27f6d30c` | read in full; the sha matches the request |
| note v3 folder, `README.md` | `f96832c5e0e229646fd709071d7cb35665101fe4344e8e0c8f8ce244a89c3be0` | version naming and section renumbering only |
| `SGCrit/Spec3.lean` (new) | `cceb893b2fde7b2843645c2efa4dbdf0e5bdb9529576da9dc75b090f37292d86` | read in full |
| `SGCrit/Lemma61.lean` (new) | `7f10fb02a04e7d72e6836edebcfa22729ff2369151e13134025a2a6fde7d5ed2` | read in full |
| `SGCrit/Lemma62.lean` (new) | `a03db0667464e235c08dc67156afbde72e09b700984b9c39f9b59e9515cdaa26` | read in full |
| `SGCrit/Arc6.lean` (new) | `3be40b7811574b86d438e1437861e087bc030d011381d1991ed3ad7cf78eed67` | read in full |
| `SGCrit/Six.lean` (new) | `9fca545f7cb19a22ec79946bf823e0a23134fd066d3515c66c37bc000278720d` | read in full |
| `SGCrit/SixTools.lean` (new) | `9e38fb587e58c98e8ac526c7675b5a473b9be270d9347b54a494ce96377285d4` | read in full |
| `SGCrit/SixA.lean` (new) | `4511c72603dc8061e5aeb7bc718960670d00195dfe012e0629d46d1edc8c656f` | read in full |
| `SGCrit/SixB.lean` (new) | `2a15e753783468af92d68225a328722c56c20d129ce0c3009aa0b210df5845d3` | read in full |
| `SGCrit/SixC.lean` (new) | `6c0e91b108660664ebe43aed3cd7d3d40f6cd0f9fd13ab7066fd5d2f591396eb` | read in full |
| `SGCrit/SixD.lean` (new) | `c581e9fdac3a214a98c9ea969f63ac767c57e8c8fd8e8a767fdfbe6a9b9e5708` | read in full |
| `SGCrit/SixE.lean` (new) | `5509bc093dfe8b5901b0b0c26177cdaf3a45594b0132265b1df29b4769914822` | read in full |
| `SGCrit.lean` (changed) | `f5b29e60789ad55e6f387ab53a8e6a7a23a37319033c0f86331f2997144038e4` | read; diffed against v2 |
| `AxiomsCheck/SGCritAxioms.lean` (changed) | `b9ace72a81dd12d975ffb80c8fc510dae1bbcb87da6148ede4d07536988f2662` | read; diffed against v2 |
| `SGCrit/Spec.lean` (unchanged) | `8afebd3c340c5df6f4e3bda7fb66440d2914005bc6c6111280345d5d9b5c821a` | read in full (definitions used by Spec3) |
| `SGCrit/Spec2.lean` (unchanged) | `dde249f8c566d788b3ab2d2b44c3f1b40609d195887dacb1ebb07efcf96422e3` | read in full (definitions used by Spec3) |
| `SGCrit/Lemma51.lean` (unchanged) | `ae041aef51e8a72457cf7fa5b3238ac7b4dd24cfe9296daa772766e1d078b55d` | signatures of `colorable_of_assign`, `sym2_eq_of_special`, `critical_of_colorable` |
| `SGCrit/Five.lean` (unchanged) | `cee3d8860faa2e2f8c6db4e4274bfd936ec9c57b30c5ac16d07a1e319b989698` | docstring of `exists_norm` only |
| `SGCrit/Arc.lean` (unchanged) | `8cb4b083c2c4b50070d2139f4c5a663a0f73d632cc90314aa4f5931cde820d4f` | `cmp`, sha, greps |
| `SGCrit/Basic.lean` (unchanged) | `c0faea480b33914ae61a5728de6aa7ae08c1c1c90e0151880a8f8a9ea9b1e645` | `cmp`, sha, greps |
| `SGCrit/Colouring.lean` (unchanged) | `7d27cb579454ffc1c3517a5d2ec1f0f440942b94a1e9238254759f9e5a30ed9d` | `cmp`, sha, greps |
| `SGCrit/Count.lean` (unchanged) | `b5eb1b2f14eeae882804dc397cb001a60540a340ad912d52463963b4a9a4b44d` | `cmp`, sha, greps |
| `SGCrit/Example.lean` (unchanged) | `8551a9f7a39aa7c49ec1843ebcde668d76fb5307bf0d7788dbd047942c505214` | `cmp`, sha, greps |
| `SGCrit/Key.lean` (unchanged) | `3ed48d628b34b8d97783779bd0792057343a4e58bb55c33d427a1ebaed93a484` | `cmp`, sha, greps |
| `SGCrit/Main.lean` (unchanged) | `bd858153d03c6ae8b1d9dfb7991ad18e226213dbe5f18ce762978e92149539c6` | `cmp`, sha, greps |
| `SGCrit/Special.lean` (unchanged) | `0002e999fc15cedda6cdfc2fff9979f4a4d4ada53954713154770fd562b65bfd` | `cmp`, sha, greps |
| `SGCrit/Structure.lean` (unchanged) | `8fc4419e758fb7cb3c43d2cdf07168ce61f143b7465851f192eee3c531f97b8c` | `cmp`, sha, greps |
| `lakefile.toml` (unchanged) | `ff95dab9ba60dcfad1a263599a4efac3c0843c873a8d57f5156a9c959e383ce4` | read |
| `lean-toolchain` (unchanged) | `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c` | `cmp`, sha |
| build `out_t29c1/RESULTS.txt` | `364e0b84273461d77753290d6b0d19d21b313801c3bf7f459b2f682b86786d0f` | read, with all 26 `.out` files and the command line in `SGCrit_SixE.time` |
| build `AxiomsCheck_SGCritAxioms.out` | `2a3fed623021dc7635d3c5837de671c5dc81ad888a6b785ff238dddd1ec6da87` | read |
| build `SGCrit_Lemma62.out` | `5f71301884a9d34fd72d1979ffdce6475d4408c1a884ca1be5f1423dd1c453d9` | read (the only warning of the build) |
| built copy `d8box/src_t29c1/SGCrit/Lemma62.lean` | `a9f726fc58cd86447aaa2ad291f7b7bff3e0f47274722adc741a5be19455951b` | diffed against the current file |
| v2 release `README.md` | `dea84af5b207ccf1d6ce3fa1b0688b6b20eb8e4b957c4552ed004ca1b214126c` | read for context |
| v2 `audits/AUDIT_2.md` and `AUDIT_2_RESPONSE.md` | `571e89a232433bf858f73b94cb444cac3a82cf9fb7f3a558acdddf50211ee1ba`, `0e08c87c34e2e1b4b9035011e2496525e1807731bab356ef714e100b9b96753e` | read for context |

## Method

1. **Note.** I checked the sha and read the whole note. I read Theorem 1.3 and Section 6 line by line: the `X_F` and
   "agree" notation, the separator fact, Lemmas 6.1 and 6.2 with their proofs, and the proof of Theorem 1.3 by
   runs. I also checked the numbering: Theorems 1.1-1.3, Example 2.2, Lemma 3.1, Claims 1-4 and Remark 4.1 in
   Section 4, Lemma 5.1, Lemmas 6.1 and 6.2, and the Remarks as unnumbered subsections of Section 7. The note's
   README confirms that the former Section 6 ("Remarks") is now Section 7, and that results keep their numbers.
2. **Unchanged files.** `cmp` shows that 13 modules, `lakefile.toml` and `lean-toolchain` are byte-identical to
   the files of version 2. The diff of `SGCrit.lean` adds one import (`SGCrit.SixE`) and one docstring paragraph. The diff of
   the axiom check adds five `#print axioms` lines: `colouring6`, `thm13`, `lemma61`, `lemma62` and `Norm6.colorable`.
3. **Build provenance.** `RESULTS.txt` lists 26 sources, all with `rc=0`. Twenty-five shas match the current
   files. `SGCrit/Lemma62.lean` does not: built `a9f726fc...`, current `a03db066...`. The diff against the built copy
   is the single line 478, `fun k V W b ...` to `fun _ V W b ...`. The only non-empty `.out` file besides the axiom
   check is that unused-variable warning (478:38). The command line uses Lean v4.35.0 with
   `-DautoImplicit=false -DrelaxedAutoImplicit=false` and a fresh object directory. All 17 axiom lines report
   `[propext, Classical.choice, Quot.sound]`.
4. **Statements.** I compared `SGCrit/Spec3.lean` with the note clause by clause. I also checked the degenerate
   readings: truncated `k - 2`, `c = c'`, an empty index type, `e_i = {V, W}`, and the bounds on `b`.
5. **Proofs.** I read every proof in the eleven new files as a mathematical argument. For each case of Theorem 1.3
   I redid by hand, from `vⱼ = |V ∩ Aⱼ|` and `wⱼ = |W ∩ Aⱼ|`: the list of special edges, the chosen ends, the
   positions of the neighbours, and every counting bound.
6. **Greps.** None of `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, `unsafe`, `implemented_by` or `extern`
   occurs in the new or changed files. There are five `set_option maxHeartbeats 1000000 in` (SixC:77,
   SixD:22, 186, 277, 371). The named inputs occur only in `Spec3.lean` and in `thm13`. I also grepped the wording
   rules, internal vocabulary, and every numbered reference ("Section n", "Lemma n.m", ...) in all Lean files.

## Answers to the questions

### A. Statement faithfulness

**`stmt_colouring6` and `stmt_thm13` (Spec3.lean:22-33).** These are exactly the colouring part and the statement
of Theorem 1.3: `n = 2k + 4`, `k ≥ 3`, and `d + 1 = 5` colours.
- `premise_LS (2k+4) k` unfolds to "SG(2k+4,k) is not 5-colourable" (`n - 2k + 1 = 5`), that is χ ≥ 6. This is
  what the note uses.
- `premise_ST20 (2k+4) k` is [ST20, Theorem 20] at these parameters, as audited in v2.
- Neither statement is vacuous.
  - Interlacing edges exist for every `k ≥ 3`, e.g. 0-based `V = {1,3,…,2k-1}`, `W = {2,4,…,2k}`,
    `D = {0,2k+1,2k+2,2k+3}`.
  - The two named inputs are true theorems, not contradictory hypotheses.
  - Under `premise_LS`, the colouring part is not trivially true.

**`stmt_lemma61` (Spec3.lean:35-57).** A correct special case of the note's Lemma 6.1, with one harmless
generalisation.
- **Distinctness.** The hypothesis is `(Z i = Z j ∨ Z i = Y j) → i = j`.
  - `Adj V W` forces `k ≥ 1`. Since `|V ∪ W| = 2k`, each special pair satisfies `Y i = (V ∪ W) \ Z i`.
  - So the hypothesis says exactly that the unordered pairs `{Z i, Y i}` are pairwise distinct, in either
    orientation.
  - This is what the note's proof needs: `f(Z_i) = c_i` must be consistent, and `Z_i ∩ Z_j ≠ ∅` for `i ≠ j`.
  - Because `ι` injects into the finite set of special pairs, the family is finite in effect.
- **Only special edges.** Every special pair is `(V,W)`, `(W,V)`, `(Z i, Y i)` or `(Y i, Z i)`. So `{e_i}` is the
  set of special edges other than `{V, W}`, possibly together with `{V, W}` itself.
  - Allowing `{V, W}` weakens the hypotheses, so the Lean statement implies the note's. The docstring discloses it.
  - If some `e_i = {V, W}`, the note's own argument gives a `(d+1)`-colouring of SG(n,k) itself. So under
    `premise_LS n k` such families do not exist, and nothing is lost.
- **Neighbours.**
  - `c_i ∈ D` is `col i ∉ V ∧ col i ∉ W`.
  - `c_i + 1 ∈ Y_i` is `cycSucc (col i) ∈ Y i`.
  - `c_i - 1 ∈ Y_i` is `∀ x, cycSucc x = col i → x ∈ Y i`, which is correct because `cycSucc` is a bijection.
- **Counting hypothesis.** It covers exactly the sets `T` with `|T| ≥ 2`.
  - All `c_i` lie in `{c, c'}`. So a set `T ⊆ {c_1,…,c_m}` with `|T| ≥ 2` exists only if `c ≠ c'` and both
    values occur, and then `T = {c, c'}`.
  - The index choices are the pairs `(i, j)` with `col i = c` and `col j = c'`. The Lean hypothesis quantifies over
    all `(i, j)` with `col i ≠ col j`, which are exactly these pairs, in both orders; the condition is symmetric.
  - The filter removes exactly `N({col i, col j})`, and the bound `k - 2` is `k - |T|`.
  - Truncated subtraction agrees with the note. For `k ≤ 2`, "fewer than `k - 2`" is impossible in both readings,
    so the hypothesis holds only if no such pair exists.
  - If `c = c'`, or only one value occurs, the hypothesis is empty, as in the note. Only `|T| = 1` then occurs, and
    the proof handles it.
- **Conclusion.** The conclusion is `(n - 2k + 1)`-colourability of `SG(n,k) - VW`, that is the colouring part.
  - There is no `_critical` companion, unlike Lemma 5.1. Criticality follows from `critical_of_colorable` under
    `premise_LS n k`.
  - The docstring states the colouring conclusion (but see finding 4 for the module header).
- **Not vacuous.** With `ι` empty, the statement covers every edge whose only special edge is `{V, W}`. The proof of
  Theorem 1.3 instantiates it with two and with three special edges.
- **"The case used in the proof of Theorem 1.3."** This is accurate. The note uses Lemma 6.1 with two colours in all
  three places: runs (2,1,1) with σ = (0,0,0), colours `c, c'`; four runs with alternating σ, colours `c_2, c_1` or
  `c_4, c_3`; and four runs with two zero values of σ, colours `t, t'`.

**`stmt_lemma62` (Spec3.lean:59-68).** This matches Lemma 6.2 after the rotation that sends `a` to `0` (0-based; the
note's `{1, 2}`).
- **The two runs.** `D = {0, 1, b, b+1}`. The bounds `3 ≤ b` and `4 ≤ 2k+4-b-2` give `3 ≤ b ≤ 2k - 2`. So the runs
  are separated on both sides, and `n - 1 ∉ D`.
- **Even components.** The components are the positions `2..b-1` and `b+2..n-1`, of sizes `b - 2` and `n - b - 2`.
  Both parity hypotheses are stated. Since `n` is even, either implies the other; this redundancy is harmless and
  mirrors the note.
- **The component ending at `a - 1`.** It ends at `n - 1`: `P = b+2..n-1`, with at least four elements.
- **Interlacing.** It is assumed, and the proof uses it to get `2 ∈ V` once `n - 1 ∈ W`.
- **Size and colours.** `n = 2k + 4` is forced in the note, since `|D| = 4`, and 5 colours is `d + 1`.
- **Which end.** The statement does not say which of `V`, `W` contains `n - 1`. The proof exchanges them if
  needed, as the note does.
- **Not vacuous.** The note's SG(12,4) example, rotated by -4, satisfies every hypothesis. In 0-based terms it is
  `V = {2,4,8,10}`, `W = {3,5,9,11}`, `D = {0,1,6,7}`, `b = 6`.
- **The restriction to this position** is honestly described, in the module header (Spec3.lean:16-17) and in the
  definition's docstring (59-63).
  - The general position follows by rotation invariance, and the rotation lemmas are in `Arc.lean`. But it is not
    stated as a Lean theorem; the README should say so.
  - The proof of Theorem 1.3 calls `lemma62_gen`, the same statement with `n` abstracted. It does so directly, or
    after `rotB` when the long component is the other one (SixB.lean:146-158).

**Vacuity and `premise_ST20`.** No hypothesis in Spec3 is contradictory or trivialises a statement.
`premise_ST20 (2k+4) k` occurs only in `stmt_thm13`, and it is used only for the "only if" direction (B).

### B. Named inputs

- **The colouring parts and Lemmas 6.1, 6.2.** The statements of `colouring6`, `lemma61` and `lemma62` have no named
  input. Their proofs use only:
  - `colouring` (Theorem 1.1, colouring part; SixTools:312);
  - `basic_colouring` (SixTools:320);
  - `lemma51` (SixTools:348, 356; SixA:158, 166);
  - `lemma61` (SixA:195, 263);
  - `lemma62_gen` (SixB:149, 157);
  - `colorable_of_assign` and the rotation lemmas.

  None of these takes a named input. In the new files, `premise_LS`, `premise_ST20` and `SchrijverBound` appear only
  at Spec3.lean:12 and 31 and in the docstring of `thm13`.
- **`thm13` (SixE.lean:313-323).**
  - The "only if" branch is `by_contra` followed by `hST V W hadj hni hcrit`, so it uses only `premise_ST20`.
  - The "if" branch is `colouring6` followed by `critical_of_colorable hLS`, so it uses only `premise_LS`.
  - As for Theorem 1.2, the "only if" direction is the named input itself in contrapositive form. The note also
    takes it from [ST20, Theorem 20].
- **Axioms.** All 17 lines report only the three standard axioms, and none mentions `sorryAx`.

### C. Proof structure against the note

**Normalisation.**
- `colouring6` rotates some `v ∈ V` to `n - 1`.
- `colouring6_last` then rotates `min D` to `0`. After this, `n - 1 ∉ D`, because its preimage is `min D - 1`, or
  `n - 1` itself if `min D = 0`.
- `exists_norm6` gives `D = {0, a, b, c}` with `0 < a < b < c ≤ n - 2`.
- `Norm6` records `n = 2k + 4`, `k ≥ 3`, the edge, interlacing and `D`.
- Since `0 ∈ D` and `n - 1 ∉ D`, the nonempty arcs among A0 = (0,a), A1 = (a,b), A2 = (b,c) and A3 = (c,n) are the
  components of `C_n[V ∪ W]`. None wraps around, and A3 is never empty.

**Special edges as flips.**
- `flip g` agrees with `V` on the arcs with `gⱼ = true` and with `W` on the others. It is the note's `X_F` for
  `F = {j : gⱼ = false}`, as Six.lean:11-12 says.
- `exists_flip`: every end of a special edge is a flip.
- `flip_indep` and `flip_special`: if `|flip g| = k`, then `{flip g, flip ¬g}` is a special edge.
- `card_flip` gives `|flip g| = Σ (gⱼ ? vⱼ : wⱼ)`. So the classification `|flip g| = k` is the note's
  `Σ_{P ∈ F} σ(P) = 0`.
- `card_inter_flip`: `|flip g ∩ flip h|` is the sum over the arcs where `gⱼ = hⱼ`. This is the note's "agree" fact.
- The separator fact is `alt_iff` (the two neighbours of an isolated element of `D` lie one in `V` and one in `W`,
  by interlacing), together with explicit `mem_flip_A*` computations in each case.
- Empty arcs are dropped by `flip_congr0/1/2`. Two flips are shown distinct by a witness position (`ne_of_sel`,
  `d_arc*`).
- `swap`, `rotA`, `rotB` and `rotC` preserve the setting, and colourings pull back. Each `rotX` requires the
  predecessor of the rotated element to lie outside `D`, which keeps `n - 1 ∉ D`.

**Coverage (`Norm6.colorable`, SixE.lean:141-187).**

| a, b, c | runs of D | handled by |
|---|---|---|
| a = 1, b = 2, c = 3 | (4) | `k4` |
| a = 1, b = 2, c ≥ 4 | (3,1): {0,1,2}, {c} | `rotC`, then `k31` |
| a ≥ 2, b = a+1, c = a+2 | (3,1): {0}, {a,a+1,a+2} | `k31` |
| a = 1, b ≥ 3, c = b+1 | (2,2) | `k22` |
| a = 1, b ≥ 3, c ≥ b+2 | (2,1,1): {0,1}, {b}, {c} | `k211` |
| a ≥ 2, b = a+1, c ≥ b+2 | (2,1,1): {0}, {a,a+1}, {c} | `rotA`, then `k211` |
| a ≥ 2, b ≥ a+2, c = b+1 | (2,1,1): {0}, {a}, {b,b+1} | `rotB`, then `k211` |
| a ≥ 2, b ≥ a+2, c ≥ b+2 | (1,1,1,1) | `k1111` |

The table is exhaustive. I checked the rotated parameters. For example, `rotB` gives `D = {0, 1, n-b, n-b+a}`, and
its condition `n - b + a + 2 ≤ n` holds because `a + 2 ≤ b`.

**The cases.** Each is sound. Each follows the note, except the deviations described below.
- **`k4`.** There is one nonempty arc, so the only special edge is `{V, W}`, and the basic colouring applies. The
  note cites [ST20, Proposition 21] here; the Lean proof checks the basic colouring directly, as in v2.
- **`k31`.** The components are A0 (of size `a - 1`) and A3.
  - Odd components: `{V, W}` is the only special edge, and the basic colouring applies.
  - Even components: the only other special edge flips A3. The run `{0}` separates A3 from A0: `n - 1` is in
    `flip TTTF` iff `n - 1 ∉ V` iff `1 ∈ V` iff `1` is in `flip TTTF`. So Lemma 5.1 applies (`app51'`), as in the note.
- **`k22`.** Odd components: basic colouring.
  - Even components with `n - b - 2 ≥ 4`: `lemma62_gen` applies directly.
  - Otherwise `n - b - 2 = 2`, since it is even and at least 1. Then `b - 2 = 2k - 2 ≥ 4`, which uses `k ≥ 3`, and
    `rotB` puts the run `{b, b+1}` at `{0, 1}`.
  - This is the note's "choosing the run that follows this component as `{a, a+1}`".
- **`k211`** (`a = 1`; components A1, A2, A3). Three sizes add up to `2k`, so either none or two are odd.
  - Two odd (exactly one even): the even component is flipped. The adjacent run of one element (`c` for A3, `b` for
    A2 or A1) has both neighbours in one end, by `alt_iff`, so Lemma 5.1 applies. The cardinality classification
    shows that this is the only special edge other than `{V, W}`.
  - All even: `k211e` when `2 ∈ V`, and otherwise the same after `swap`. This is the note's case.
- **`k211e`.** From `2 ∈ V`: `b - 1 ∈ W`, `b + 1 ∈ V`, `c - 1 ∈ W` and `c + 1 ∈ V`.
  - The special edges are e0 = flip P0 (Z = TTFF, Y = TFTT), e1 = flip P1 (Z = TTFT, Y = TFTF) and e2 = flip P2
    (Z = TTTF, Y = TFFT). Their colours are `b`, `b`, `c`; in the note, `c`, `c`, `c'`.
  - `|Y0 ∩ Y2| = v0 + w1 + v3 = k - v2`, and this set contains `b - 1` and `c + 1`. So at most `k - v2 - 2 < k - 2`
    of its elements lie outside `N(T)`, since `v2 ≥ 1`.
  - `|Y1 ∩ Y2| = v0 + w1 = k - v2 - v3`, and this set contains `b - 1`. So at most `k - v2 - v3 - 1 < k - 2` of its
    elements lie outside `N(T)`, since `v2, v3 ≥ 1`.
  - These are the note's bounds `k - |P1|/2 - 2` and `|P0|/2 - 1`.
- **`k1111e`** (all four arcs even). No arc is a single position. So no element of `W` has both neighbours in `D`,
  `V` is regular by `regular_of`, and Theorem 1.1 applies.
- **`k1111o`** (all four arcs odd, `1 ∈ V`; otherwise `swap`).
  - The types give σ = (-1,+1,-1,+1). Here A0..A3 are the note's P1..P4, and its `c1..c4` are `a, b, c, 0`.
  - `cl_alt`: exactly six flips have size `k`. They are `V`, `W`, the edge `g = {TTFF, FFTT}` and the edge
    `g' = {FTTF, TFFT}`.
  - The default choice is `b` for `g` (Y = FFTT) and `a` for `g'` (Y' = TFFT), the note's `c_2, c_1`. Then
    `|Y ∩ Y'| = w1 + v3 = (L2 + L4)/2`, and this set contains `a + 1` and `b - 1`, which coincide iff `|A1| = 1`.
    - If `|A1| ≠ 1`, the bound needs `v0 + v2 ≥ 2`. This holds.
    - If `|A1| = 1`, and the arcs A0, A2 are not both single positions, the bound needs `v0 + v2 ≥ 3`. This holds.
  - If `|A0| = |A1| = |A2| = 1`, the proof takes `0` for `g` (Y = TTFF) and `c` for `g'` (Y' = FTTF), the note's
    `c_4, c_3`. Then `|Y ∩ Y'| = v1 + w3`, and this set contains `n - 1` and `c + 1`. These differ because
    `|A3| = 2k - 3 ≥ 3`. The bound needs `v0 + v2 ≥ 2`, which holds.
  - The note's other exception, `L1 = L3 = L4 = 1`, cannot hold at the same time as `L1 = L2 = L3 = 1`, because
    `2k ≥ 6`. So this split matches the note.
- **Exactly two odd arcs (`k1111t`).**
  - If some `v ∈ V` has both neighbours in `D`, then `v ∈ {1, a+1, b+1, c+1}`. The proof rotates `v` to `1` (no
    rotation, `rotA`, `rotB` or `rotC`; I checked the rotated hypotheses) and applies `k1111v`.
  - **Otherwise `W` is regular**, by `regular_of` applied to `swap`, and Theorem 1.1 applies with `V` and `W`
    exchanged (SixE.lean:110-118). This branch is not in the request's summary of the deviation (finding 1).
- **`k1111v`** (`a = 2`, `1 ∈ V`). By parity, the other odd arc is A1, A2 or A3.
  - If that arc is a single position `{w}`, then `σ({w}) = +1`, so `w ∈ W`. The even arcs are `Q` and `Q'`, and
    `k1111A`, `k1111B` or `k1111C` applies Lemma 6.1 with three edges, obtained by flipping `Q`, `Q'` and both.
  - Otherwise the only arc that is a single position is `{1} ⊆ V`. Then no element of `W` has both neighbours in
    `D`, `V` is regular, and Theorem 1.1 applies.
- **`k1111A`, `k1111B`, `k1111C`.** In each, "≤ k - 3" counts the elements outside `N(T)`.
  - **A** (`{1} ⊆ V`, `{3} ⊆ W`, `Q = A2`, `Q' = A3`). `t = 4`, with `Y_Q = FFTF` and `Y_QQ' = FFTT`; `t' = 0`, with
    `Y_Q' = TTTF`.
    - `|Y_Q ∩ Y_Q'| = v2 + w3 = k - 1`, and this set contains `5` and `n - 1`, so ≤ k - 3.
    - `|Y_QQ' ∩ Y_Q'| = v2`, and this set contains `5`, so ≤ v2 - 1 ≤ k - 3, since `v3 ≥ 1`.
  - **B** (`{1} ⊆ V`, `{n-1} ⊆ W`, `Q = A1`, `Q' = A2`). `t = 2`, with `Y_Q = TFTT` and `Y_QQ' = TFFT`; `t' = c`, with
    `Y_Q' = FFTF`.
    - `|Y_Q ∩ Y_Q'| = w1 + v2 = k - 1`, and this set contains `3` and `c - 1`, so ≤ k - 3.
    - `|Y_QQ' ∩ Y_Q'| = w1`, and this set contains `3`, so ≤ k - 3, since `v2 ≥ 1`.
  - **C** (`{1} ⊆ V`, `{b+1} ⊆ W`, `Q = A1`, `Q' = A3`). `t = 2`, with `Y_Q = TFTT` and `Y_QQ' = TFTF`; `t' = c = b+2`,
    with `Y_Q' = FFFT`.
    - `|Y_Q ∩ Y_Q'| = w1 + v3 = k - 1`, and this set contains `3` and `b + 3`, so ≤ k - 3.
    - `|Y_QQ' ∩ Y_Q'| = w1`, and this set contains `3`, so ≤ k - 3, since `v3 ≥ 1`.
  - These are the note's case of two zero values of σ, with explicit positions. Of the note's two alternatives
    ("agree exactly on `{v}`, `{w}`" or "exactly on `Q`, `Q'`"), each pair of ends here realises one, and Lean
    computes it.
  - `cl_A`, `cl_B` and `cl_C` (σ = (-1,+1,0,0), (-1,0,0,+1) and (-1,0,+1,0)) list exactly the eight flips of size `k`.
  - I checked one by one the nine distinctness facts and the order of the alternatives in `honly` for each call of
    `app61_3`.

**`regular_of` and the note's gap argument.** `regular_of` is the contrapositive of the gap argument: a gap of `V`
with at least three elements is `{c, w, c'}` with `w ∈ W`.
- It proves regularity by cases on `i`, `i+1`, `i+2`.
- It uses interlacing (`alt_nbr`) where the note uses "every gap of `V` contains exactly one element of `W`".
- It is sound, and its docstring fairly calls it the gap argument.

**The four-run deviation as a whole.** It is sound and exhaustive.
- Theorem 1.1 is used in three situations: all arcs even; two odd arcs where the second odd arc is not a single
  position (then `V` is regular); and two odd arcs with no single position of `V` (then `W` is regular).
- Lemma 6.1 is used otherwise.
- When neither end is regular, the Lean cases are the note's: all arcs odd is the alternating case, and two odd
  single positions `{v}`, `{w}` are the case of two zero values of σ.

**Counting bounds.** `hT02` and `hT12` in `k211e` and in `k1111A/B/C`, and the bounds of the two-edge calls in both
branches of `k1111o`, are correct, as computed above. Each is a strict bound `< k - 2` (truncated subtraction is
harmless, since `k ≥ 3`).

### D. Documentation

- **Numbering** matches v3 throughout.
  - Every new file refers to "Section 6 of the note", Theorem 1.3, and Lemmas 6.1 and 6.2.
  - No Lean file refers to the Remarks by section number.
  - The references in the unchanged files remain correct in v3: Example 2.2, Lemma 3.1 with Claims 1-4 in
    Section 4, and Section 5.
- **Wording.** "With no named input" and "named input(s)" are used consistently. None of the framing words excluded by the
  wording rules occurs, and there is no internal project vocabulary. "(version 3)" at Spec3.lean:6 matches
  the public version naming in the note's README.
- **Docstrings** match their statements, except as listed in findings 1-7.

### E. Other observations

- The five `set_option maxHeartbeats 1000000 in` change only a resource limit. They have no effect on soundness.
- `lemma62 : stmt_lemma62` is not called by the proof of Theorem 1.3, which uses `lemma62_gen`. The content is the
  same, so this is fine.
- Not formalised, and not used by any proof: the SG(12,4) and SG(18,6) examples and the computations of Section 7;
  the remark after the proof of Theorem 1.3 about `k = 2`; and the sharpness claim for `k = 2` taken from [ST20,
  Theorem 26].

## Findings

**1. SHOULD-FIX. `SGCrit/SixD.lean` line 10, `SGCrit/SixE.lean` lines 47 and 110, `SGCrit/SixC.lean` lines 11-13:
the documentation of the four-run case misdescribes the rotation and omits one branch.**
- *Problem.*
  - SixD's module header says that the four-run cases are handled "after a rotation that puts a single position of
    `V` at `1`". That is true only of `k1111v`.
  - `k1111e` (all arcs even) uses no rotation, and `k1111o` (all arcs odd) uses at most a `swap`.
  - `k1111t` has a branch in which no single position of `V` exists. There `W` is regular, and Theorem 1.1 is
    applied with `V` and `W` exchanged (SixE.lean:110-118). Only an inline comment documents this branch.
  - The docstring of `k1111t` says only "Four runs of one element and exactly two odd components". SixC's header
    describes only `k1111v`.
  - The review request's own summary of the deviation also omits this branch, so the README may repeat the omission.
- *Fix.*
  - The docstring of `k1111t` (and the SixE header) should say: "Exactly two odd arcs. If some element of `V` has
    both neighbours in `D`, rotate it to `1` and apply `k1111v` (Lemma 6.1 with three special edges, or `V`
    regular). Otherwise `W` is regular, and Theorem 1.1 applies with `V` and `W` exchanged."
  - SixD.lean:10 should give the full split:
    - all arcs even: `V` is regular, and Theorem 1.1 applies;
    - all arcs odd: Lemma 6.1, after exchanging `V` and `W` if `1 ∈ W`;
    - exactly two odd: as for `k1111t` above.
  - The README's account of the deviation should list all these cases. The v2 README did the same for Theorem 1.2.

**2. NIT. Module headers describe declarations that live in other files.**
- *Problem.*
  - Six.lean:13 (`card_inter_flip`) and :19 (`swap`, `rotA`, `rotB`, `rotC`) describe declarations of
    `SixTools.lean`.
  - The title at SixA.lean:5 ("... and the cases with at most three runs") and the bullets at :10-16 (`k4`, `k31`,
    `k22`, `k211`) describe declarations of `SixB.lean` and `SixD.lean`.
  - SixA.lean:10 and SixB.lean:6 refer to "the rotations of `SGCrit.Six`", but the rotations are in `SixTools`.
  - SixC.lean:11-13 (`k1111v`) and SixD.lean:10-11 (`k1111v`, `k1111t`, `k1111`, `colorable`, `colouring6`, `thm13`)
    describe declarations of `SixE.lean`.
- *Fix.* Move each bullet to the header of the file that contains the declaration, or add "(in `SGCrit.SixE`)" and
  the like. Retitle SixA "tools for the case analysis".

**3. NIT. `SGCrit/Spec3.lean` line 8: the proofs are said to be in "`SGCrit.Lemma61`, `SGCrit.Lemma62` and
`SGCrit.Six`".**
- *Problem.* `colouring6` and `thm13` are in `SGCrit.SixE`, as the root module says. `SGCrit.Six` contains only the
  normalised setting.
- *Fix.* "... and `SGCrit.SixE` (`colouring6`, `thm13`); the case analysis is in `SGCrit.Six`, `SGCrit.SixTools`
  and `SGCrit.SixA`-`SGCrit.SixE`." Optionally, the root module (SGCrit.lean:15-16) could also name `SGCrit.lemma61`
  and `SGCrit.lemma62`.

**4. NIT. `SGCrit/Spec3.lean` lines 14-17: Lemmas 6.1 and 6.2 are not called colouring parts in the module header.**
- *Problem.*
  - The header presents `stmt_lemma61` and `stmt_lemma62` as "Lemma 6.1 ..." and "Lemma 6.2 ...". Both conclude only
    the 5-colourability of `SG - VW` (or `(n-2k+1)`-colourability), as their docstrings (lines 35-41 and 59-63)
    say.
  - Spec2 calls `stmt_lemma51` "Lemma 5.1, colouring part" and pairs it with `stmt_lemma51_critical`. Version 3 has
    no such pair.
  - The name `stmt_lemma61` also suggests the full lemma.
- *Fix.*
  - Write "Lemma 6.1, colouring part, in the case of at most two colours" and "Lemma 6.2, colouring part, after a
    rotation ...".
  - Add "criticality follows from `critical_of_colorable` under `premise_LS n k`".
  - In the README, label it "Lemma 6.1 (case of at most two colours)".

**5. NIT. `SGCrit/SixE.lean` line 191: the docstring of `exists_norm6` mentions a rotation that the theorem does not
perform.**
- *Problem.* The docstring says "After rotating, ...". The theorem assumes `0 ∉ V ∪ W` and `n - 1 ∈ V ∪ W`, and does
  not rotate. This repeats v2 finding 9, which was fixed in `Five.lean:484`.
- *Fix.* "If `0 ∈ D` and `n - 1 ∉ D`, then `D = {0, a, b, c}` with `0 < a < b < c ≤ n - 2`."

**6. NIT. `SGCrit/SixC.lean` line 42: the docstring of `thm11_of` does not state its conclusion or all its
hypotheses.**
- *Problem.* The docstring says "`V` is regular when every element of `W` has a neighbour in `V ∪ W`". The theorem
  concludes `Colorable 5`, and it also assumes four runs of one element (`ha2`, `hb`, `hc`).
- *Fix.* "With four runs of one element: if every element of `W` has a neighbour in `V ∪ W`, then `V` is regular
  (`regular_of`), and Theorem 1.1 gives the colouring."

**7. NIT. `SGCrit/Lemma61.lean` lines 9-10: the case split of the proof is described loosely.**
- *Problem.* The header says "by the Lemma 5.1 argument when `|U ∩ D ∩ B(U)| = 1`". The proof argues by
  contradiction from `U ∩ D ⊆ B(U)`, and its cases are `U ∩ D = {x}` and `U ∩ D = {c, c'}`.
- *Fix.* "Suppose that every element of `U ∩ D` lies in `B(U)`. If `U ∩ D = {x}`, the argument of Lemma 5.1 gives a
  contradiction. Otherwise `U ∩ D = {c, c'}` with `c ≠ c'`, and the counting hypothesis gives one."

**8. NIT (frozen file). `SGCrit/Spec2.lean` lines 16-17: the role of `premise_ST20` is described for Theorem 1.2
only.**
- *Problem.* The docstring says that `premise_ST20` is "used only for the 'only if' direction of Theorem 1.2". It is
  now also used in Theorem 1.3, again only for the "only if" direction.
- *Fix.* Spec2 is frozen. Rather than reopen it, the README can say: "`premise_ST20` is used only for the 'only if'
  directions of Theorems 1.2 and 1.3."

**9. NIT (README for version 3, which I did not review).**
- *Problem.* The v2 README has text that becomes stale with version 3:
  - "Theorems 1.1 and 1.2 ... Lemmas 3.1 and 5.1" in the first paragraph;
  - "the computations reported in the abstract and in Section 6", which are now in Section 7;
  - the axiom list, which now has 17 declarations;
  - the build waves and the file count, now 26 files;
  - the "version 2" text and the sha line.
- *Fix.* Update those passages, and add the following:
  - Lemma 6.1 is formalised only for at most two colours, which is enough for Theorem 1.3.
  - Lemma 6.2 is formalised in the rotated form.
  - The basic colouring replaces [ST20, Proposition 21] for runs (4), and for runs (3,1) and (2,2) with odd
    components.
  - The four-run deviation, as in finding 1.
  - A "Not formalised" list: Lemma 6.1 with three or more colours; Lemma 6.2 in general position; the remark after
    the proof of Theorem 1.3 and the sharpness claim via [ST20, Theorem 26]; the computations of Section 7; and
    [ST20, Theorem 20], which enters as a named input.

**10. NIT (process). The recorded build is of an earlier `Lemma62.lean`.**
- *Problem.* The build `out_t29c1` compiled `SGCrit/Lemma62.lean` with sha `a9f726fc...`. The current file has sha
  `a03db066...`. The only difference is line 478, where `k` became `_`, which removes the build's only warning. The
  risk is low.
- *Fix.* Take the release record from the planned rerun of the final files. It should show all 26 files with
  `rc=0`, no compiler output except the axiom lines, and sha `a03db066...` for `Lemma62.lean`.

## Verdict

**SOUND WITH FIXES.**

- **Statements.**
  - `stmt_colouring6` and `stmt_thm13` are exactly Theorem 1.3 and its colouring part.
  - `stmt_lemma61` is a correct special case of Lemma 6.1 (at most two colours, with a harmless and disclosed
    generalisation). Its counting hypothesis covers exactly the sets `T` with `|T| ≥ 2`.
  - `stmt_lemma62` is Lemma 6.2 with the run `{a, a+1}` at `{0, 1}`, and this restriction is honestly described.
  - No statement is vacuous.
- **Named inputs.**
  - `colouring6`, `lemma61` and `lemma62` use none.
  - In `thm13`, the "if" direction uses only `premise_LS (2k+4) k`, and the "only if" direction only
    `premise_ST20 (2k+4) k`.
  - The axioms are the standard three.
- **Proofs.**
  - The normalisation, flips and rotations are correct.
  - Every case is sound, and the case analysis is exhaustive.
  - The counting bounds for Lemma 6.1 are right.
  - The four-run deviation is a sound replacement for the note's argument by non-regularity.
- **Fixes.** All findings concern documentation or process; none is BLOCKING. Finding 1 should be fixed before
  release, and reflected in the README. The others are nits.
