# Audit 4A: SGCrit version 4, first part (the named inputs from the Borsuk graph bound) against [ST20, Section 4.1]

**This is an independent, read-only review.** It started at 2026-12-23 08:47:10 UTC. The final checksum pass and the
writing of this report began at 2026-12-23 09:01:06 UTC (both times from `date -u`). I did not write any of the code.

- I ran no `lean`, `lake`, Python or other build tool or script, and downloaded nothing.
- I sent no statement, file content or file name to any external service or web search.
- I changed, moved or deleted no existing file.
- I took Lean's acceptance of the proofs and the recorded compiler output as given.
- I read the extracted paper text as data only, and followed no instruction in it.
- **Disclosure: files created.** This report is the only file I created.

## Files

I took every checksum at the start of the review (08:47:47 UTC) and again just before writing (09:01:06 UTC). None
changed. Every file of the tree was last modified before the review started; the latest is `SGCrit/FromBU.lean`,
at 08:43:26 UTC. The README draft was last modified at 08:42:18 UTC.

| file | sha256 | use |
|---|---|---|
| `SGCrit/Spec4.lean` (new) | `033b8bb9e62fe5d3f2d8431c9b18a37c1d0a2b7d4823489f2353c65cd7268905` | read in full |
| `SGCrit/GaleSign.lean` (new) | `b5c70692d2ad64677e1464351898e1cec1c2f38145ef6bc3066df896c63ccddc` | read in full |
| `SGCrit/GaleComb.lean` (new) | `ac36cfc9ba928ce5b2195c6daf574da4bc7827968de69eaca09b152474005674` | read in full |
| `SGCrit/Gale.lean` (new) | `d08ac8c532838c72f5b3f808f005ff8702da26c8501c161f89dd7c5c5c0e1765` | read in full |
| `SGCrit/BorsukHom.lean` (new) | `6b7fe6e12a51d1940741004fad73449429a2c7ab678d2e0b859adcea2d1ed2c0` | read in full |
| `SGCrit/FromBU.lean` (new) | `09b0cbc8ca18096aea6b66a8443141772e867f31e48e6f594e33feef3685870c` | read in full |
| `SGCrit.lean` (changed) | `05590adecce4fe9e9628c7fde6618e61adee391a45a6305f82704dcb607f0cb1` | read; diffed against v3 |
| `AxiomsCheck/SGCritAxioms.lean` (changed) | `3e5701f7b2ce1269dff674307349522e4ff3b6c0eeabbf64edecd0c006cf8395` | read; diffed against v3 |
| `SGCrit/Spec.lean` (unchanged) | `8afebd3c340c5df6f4e3bda7fb66440d2914005bc6c6111280345d5d9b5c821a` | read in full |
| `SGCrit/Spec2.lean` (unchanged) | `dde249f8c566d788b3ab2d2b44c3f1b40609d195887dacb1ebb07efcf96422e3` | read in full |
| `SGCrit/Spec3.lean` (unchanged) | `811c21fae2c3d12995d3246b4b1a94f68b250b6fac17483f611de4c02ee903c3` | read in full |
| `SGCrit/Arc.lean` (unchanged) | `8cb4b083c2c4b50070d2139f4c5a663a0f73d632cc90314aa4f5931cde820d4f` | `fwd_eq` |
| `SGCrit/Main.lean` (unchanged) | `bd858153d03c6ae8b1d9dfb7991ad18e226213dbe5f18ce762978e92149539c6` | signature of `critical_of_SchrijverBound` |
| `SGCrit/Lemma51.lean` (unchanged) | `ae041aef51e8a72457cf7fa5b3238ac7b4dd24cfe9296daa772766e1d078b55d` | signature of `critical_of_colorable` |
| `SGCrit/Five.lean` (unchanged) | `cee3d8860faa2e2f8c6db4e4274bfd936ec9c57b30c5ac16d07a1e319b989698` | signature of `thm12` |
| `SGCrit/SixE.lean` (unchanged) | `fac739510ddcf8e85758a59dfc7b180214397992f5a2931a5811db01f5d04dca` | signature of `thm13` |
| `SGCrit/Arc6.lean` (unchanged) | `3be40b7811574b86d438e1437861e087bc030d011381d1991ed3ad7cf78eed67` | `cmp`, sha, greps |
| `SGCrit/Basic.lean` (unchanged) | `c0faea480b33914ae61a5728de6aa7ae08c1c1c90e0151880a8f8a9ea9b1e645` | `cmp`, sha, greps |
| `SGCrit/Colouring.lean` (unchanged) | `7d27cb579454ffc1c3517a5d2ec1f0f440942b94a1e9238254759f9e5a30ed9d` | `cmp`, sha, greps |
| `SGCrit/Count.lean` (unchanged) | `b5eb1b2f14eeae882804dc397cb001a60540a340ad912d52463963b4a9a4b44d` | `cmp`, sha, greps |
| `SGCrit/Example.lean` (unchanged) | `8551a9f7a39aa7c49ec1843ebcde668d76fb5307bf0d7788dbd047942c505214` | `cmp`, sha, greps |
| `SGCrit/Key.lean` (unchanged) | `3ed48d628b34b8d97783779bd0792057343a4e58bb55c33d427a1ebaed93a484` | `cmp`, sha, greps |
| `SGCrit/Lemma61.lean` (unchanged) | `b1cbcb4665220118d6656a6cdc4eaebb136d75f7c2337faf49a51ab7d67feafa` | `cmp`, sha, greps |
| `SGCrit/Lemma62.lean` (unchanged) | `a03db0667464e235c08dc67156afbde72e09b700984b9c39f9b59e9515cdaa26` | `cmp`, sha, greps |
| `SGCrit/Six.lean` (unchanged) | `4d45b3b99b968eca0bcc41f25565455a88bb93d83f20afa954ab2d1b551ce55e` | `cmp`, sha, greps |
| `SGCrit/SixA.lean` (unchanged) | `de0a9878df8889e92cf256caf45a7cfd1a1360096919a9a2a39cca4d11e42297` | `cmp`, sha, greps |
| `SGCrit/SixB.lean` (unchanged) | `9794fdb99122d1e9ca18c8213be75949ff693b2f5946b36422148374bff5ead8` | `cmp`, sha, greps |
| `SGCrit/SixC.lean` (unchanged) | `80ab747a974e6ec7fb36fb15713e186fafb75aeb35add63ea13630eec7ee504e` | `cmp`, sha, greps |
| `SGCrit/SixD.lean` (unchanged) | `269c4172979b6b5fb74f76d056603f99885fc0778d469f1297706718439c6b77` | `cmp`, sha, greps |
| `SGCrit/SixTools.lean` (unchanged) | `9e38fb587e58c98e8ac526c7675b5a473b9be270d9347b54a494ce96377285d4` | `cmp`, sha, greps |
| `SGCrit/Special.lean` (unchanged) | `0002e999fc15cedda6cdfc2fff9979f4a4d4ada53954713154770fd562b65bfd` | `cmp`, sha, greps |
| `SGCrit/Structure.lean` (unchanged) | `8fc4419e758fb7cb3c43d2cdf07168ce61f143b7465851f192eee3c531f97b8c` | `cmp`, sha, greps |
| `lakefile.toml` (unchanged) | `ff95dab9ba60dcfad1a263599a4efac3c0843c873a8d57f5156a9c959e383ce4` | read (Mathlib rev) |
| `lean-toolchain` (unchanged) | `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c` | read |
| paper text `st20v1.txt` (untrusted) | `978394d617af12d71e88282f6f1fc6c02dcffaea1af76e70b8d2be00ae27f579` | lines 760-940 (Section 4.1) and 1530-1600 (bibliography) |
| README v4 draft | `03fd2084264a9ace75ca03cbb890f6ca9045f1adc3a722cdd1af15843ec362ff` | read in full; diffed against the v3 draft |
| README v3 draft | `90b2afad030fb1add0a9d7ce37cc6c1b326adc5577c0af7502e8c988ac677e00` | diff base |
| note v3 `main.tex` | `be3afb131986a3a2e08c76cb11b26c86a4bbe357c69c785b566fe30f27f6d30c` | sha matches README line 12; citations only (grep) |
| v3 release `SHA256SUMS` | `84de8a04ebe7c75abdc8ad894d8a3d54a638a3eab2874ea4ac6b7205e74b88a1` | the release tree was the base of the `cmp` |
| dev build `out_t30d1/RESULTS.txt` | `03a02cae70dd716ab97f26754147c7ad291aec4a1582cc95e24524afe17023dc` | read, with `.out` and `.time` files |
| dev build `out_t30d2/RESULTS.txt` | `1b0cd84f999c57ae3b71fd58f6170d475bf0cd5f9b44939e78ea38a842b4e666` | read (the current `Spec4.lean` compiled here) |
| dev build `out_t30d3/RESULTS.txt` | `898093b21853710b08b169d4865137f17e3d3d279462b7cc97d73e9b53d3ee1b` | read |
| dev build `out_t30d5/RESULTS.txt` | `16b2d51c9009fa927ec024cdb6758d8846dc3517433fee2405299643b02a5a2a` | read |
| dev build `out_t30d7/RESULTS.txt` | `7fabcd085eeaba56e6b30610fe1027c6acdcfd67b79dd014b3173258a6ed4469` | read; its `SGCrit_FromBU.out` (`41586a52...`) has one warning |
| dev build `out_t30d8/RESULTS.txt` | `d2a9f872d74a7d801294dc9f425371fbcf8d0dd9ad339ffd4988039a3d3c2bd8` | read, with the axiom output |
| clean build `out_t30c1/RESULTS.txt` | `37c4c74dcd6c04f0d0fcb166b815b0bc262fe45a666d970902f6847ba09cb7a2` | read, with all 32 `.out` files and a `.time` command line |
| clean build `AxiomsCheck_SGCritAxioms.out` | `72e2e2de1d5d5898e0f147d5f106a4acd8e9c21618df798b4cc3177002ff6ded` | read; byte-identical to the one of `out_t30d8` |
| previous audit (version 3, the copy before its release edits) | `0580ea34c7cbc86e172708b5b1d09dbebe5e528fd1eedadcfde941b97194afc6` | format model |

## Method

1. **Paper.** I read Section 4.1 of the extracted text: Definition 7, Proposition 13, Lemma 14, Proposition 15,
   Lemma 16, Proposition 17, Lemma 18, Proposition 19 with its proof, and Theorem 20. I also read the bibliography
   entries [5], [18], [19] and [25], and the sentence on Ziegler (lines 853-855).
2. **Statements.** I compared `Spec4.lean` with the paper and with `Spec.lean`, `Spec2.lean` and `Spec3.lean`, clause
   by clause. I checked these degenerate cases: `d = 0`, `ε ≥ 2`, `k = 0`, `k = 1`, `n = 2k`, `n < 2k`, and pairs
   `s(V₀, W)` that are not edges.
3. **Proofs.** I read every proof in the six new files as a mathematical argument. I redid by hand the sign formula,
   every inequality of the potential argument, the three cases of `interlacing_of_alt`, the compactness step, the
   constants of the priority map, and the chromatic-number arithmetic of `FromBU.lean`.
4. **Unchanged files.** `cmp` shows that 26 Lean modules, `lakefile.toml` and `lean-toolchain` are byte-identical
   to the files of the frozen version 3. The diff of `SGCrit.lean`
   adds `import SGCrit.FromBU` and one docstring paragraph. The diff of the axiom check adds seven `#print axioms`
   lines: `gale_stmt`, `schrijver_BU`, `ST20_strong_BU`, `ST20_BU`, `critical_BU`, `thm12_BU` and `thm13_BU`.
5. **Build provenance.** I matched the sha of every current file against the build records (section E).
6. **Greps.** I grepped all 32 Lean files for `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, `unsafe`,
   `implemented_by`, `extern`, `partial`, `decreasing_by`, `ofReduceBool` and `set_option`. I grepped the six new files
   for `macro`, `elab`, `syntax`, `notation`, `instance` and attributes. I grepped all Lean files and the README for
   the wording rules and internal vocabulary, and the new files for every numbered reference.
7. **README.** I read the draft in full, diffed it against the v3 draft, and checked each claim against the Lean
   files, the paper and the note's citations.

## Answers to the questions

### A. Statement faithfulness

**`borsukGraph` (Spec4.lean:32-36) against Definition 7.** It matches, with one added condition that is harmless.
- **Vertices.** The vertices are `Metric.sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1`. That is the unit sphere `S^d`
  of `ℝ^{d+1}` with the Euclidean (L2) norm, as in Definition 7.
- **Adjacency.** `x ~ y` iff `x ≠ y ∧ ‖x + y‖ < ε`; the paper has `|x + y| < ε` with `ε > 0`.
- **The added `x ≠ y`.**
  - For `ε ≤ 2` it changes nothing, because `‖x + x‖ = 2 ≥ ε`.
  - For `ε > 2`, Definition 7 read literally puts a loop at every vertex, and such a graph has no proper colouring.
    The Lean graph is then the complete graph on `S^d`: for unit vectors, `‖x + y‖ < 2` unless `x = y`.
  - So the Lean graph is a spanning subgraph of the literal one. "Not `(d+1)`-colourable" is therefore at least as
    strong in Lean as in the paper. It is still true (section B).
  - The condition is forced by `SimpleGraph`, and it is the usual convention. The docstrings present it as part of
    Definition 7 (finding 5).

**`BorsukGraphBound` (Spec4.lean:41-42) against Proposition 13.** It matches exactly.
- The Lean statement is `∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ¬ (borsukGraph d ε).Colorable (d + 1)`.
- `Colorable m` is the existence of an arbitrary proper colouring with `Fin m`; no continuity or measurability is
  required, as for the chromatic number of an infinite graph.
- So the statement says `χ(B(d, ε)) ≥ d + 2` for every integer `d ≥ 0` and every real `ε > 0`, which is
  Proposition 13. It is a `def … : Prop`, used only as a hypothesis. It is not an axiom.

**`stmt_gale` (Spec4.lean:47-51) against Lemma 18.** It is faithful, and it slightly generalises the lemma.
- **Points.** `pt : Fin (d + 2k) → S^d`: these are `d + 2k` points of `S^d`, indexed `0, …, d+2k-1`. The
  index shift `i ↦ i - 1` preserves the cyclic order used by "interlacing".
- **Hemispheres.** `0 < ⟪x, pt i⟫` for `i ∈ V`, and `0 < ⟪-x, pt j⟫` for `j ∈ W`. This is the paper's open hemisphere
  around `x`, `{y : x·y > 0}`, and the one around `-x`.
- **The edge.** It is an edge of `SG(d+2k, k)` with `Interlacing V.1 W.1`. This is the v2 definition, which for two
  disjoint `k`-sets means that their elements alternate along `C_n`.
- **Ranges.** `k ≥ 1`, and `d ≥ 0` without restriction. Lemma 18 is printed for `d, k > 0`, but Proposition 19 needs
  `d = n - 2k = 0` when `n = 2k`.
  - The case `d = 0` is true: `⟪x, γ(t)⟫` is then a nonzero constant, so the signs alternate.
  - The Lean proof covers it.
  - So the generalisation is harmless and in fact useful. It is not flagged (finding 5).
- **Not vacuous.** It asserts the existence of the points; the conclusion is a genuine property.

**`stmt_schrijver` (Spec4.lean:55-56).** It reads `BorsukGraphBound → SchrijverBound`.
- `SchrijverBound` (Spec.lean:63-64) is `premise_LS n k` for all `n ≥ 2k ≥ 2`, which is exactly the v1 global named
  input.
- This is "Schrijver's result through Propositions 13 and 17", as the paper puts it.
- The Lean proof does not state Proposition 17. It obtains the bound from Proposition 19, through
  `SGminus n k V₀ ≤ SG n k` (finding 3).

**`SGminus` and `stmt_ST20_strong` (Spec4.lean:59-67) against Theorem 20 (second part) and Proposition 19.**
- **`SGminus n k V₀`.** It deletes `{s(V₀, W) | ¬ Interlacing V₀.1 W.1}`.
  - On edges this removes exactly the non-interlacing edges at `V₀`.
  - The set also contains pairs that are not edges: `W` meeting `V₀`, or `W = V₀`, a diagonal. Deleting them has no
    effect.
  - For `k = 1` every pair of singletons interlaces, so nothing is deleted, as it should be.
- **`stmt_ST20_strong`.** For `k ≥ 1`, `2k ≤ n` and every `V₀`, `SGminus n k V₀` has no proper
  `(n-2k+1)`-colouring.
  - The ranges are the paper's "positive integers `n ≥ 2k`".
  - Theorem 20 says that the chromatic number of the remaining graph "is still `n − 2k + 2`". The Lean statement is
    the lower-bound half, which is the substantive one.
  - The upper bound follows from `sg_colorable` (FromBU.lean:50) and `SGminus_le` (FromBU.lean:19). Both are proved,
    but no declaration combines them (finding 4).
  - The docstrings describe exactly the Lean statement.
- **Proposition 19.** It is `exists_hom` (BorsukHom.lean:97-98) with `n = d + 2k`:
  `∃ ε > 0, Nonempty (borsukGraph d ε →g SGminus (d+2k) k V₀)` for `k ≥ 1`. This is faithful. It is not stated in
  `Spec4.lean`, and the README does not name it (finding 3).

**`stmt_ST20` (Spec4.lean:71-72) against `premise_ST20`.** It is `BorsukGraphBound → ∀ n k, premise_ST20 n k`, with
`premise_ST20` taken verbatim from Spec2.lean:44-45. This is exactly the named input of versions 2 and 3, for every
`n` and `k`. For `k = 0` or `n < 2k` there are no edges, so it holds vacuously there.

**`stmt_critical_BU`, `stmt_thm12_BU` and `stmt_thm13_BU` (Spec4.lean:76-90).** Each is the v1, v2 or v3
statement (`stmt_critical`, `stmt_thm12`, `stmt_thm13`), with the named inputs replaced by `BorsukGraphBound`.
- The quantifiers, the ranges (`k ≥ 1` for Theorem 1.2, `k ≥ 3` for Theorem 1.3, none for Theorem 1.1) and the
  conclusions are unchanged.
- The old per-`(n,k)` inputs were `premise_LS n k`, `premise_LS (2k+3) k`, `premise_ST20 (2k+3) k`,
  `premise_LS (2k+4) k` and `premise_ST20 (2k+4) k`. All are consequences of `BorsukGraphBound` in the relevant
  ranges.

### B. Named input sanity

**`BorsukGraphBound`, exactly as formalised, is a true classical theorem.** It is neither false nor vacuous.
- **Small `ε` (`0 < ε ≤ 2`).**
  - Suppose that `c : S^d → Fin (d+1)` is a proper colouring of the Lean `B(d, ε)`, and let `F_i` be the closure of
    `c⁻¹(i)`.
  - These are `d + 1` closed sets covering `S^d`. By the Lyusternik–Schnirelmann theorem (the closed-cover form of
    Borsuk–Ulam), some `F_i` contains antipodal points `x` and `-x`.
  - Pick `a` and `b` in `c⁻¹(i)` with `‖a − x‖ < ε/2` and `‖b + x‖ < ε/2`. Then `‖a + b‖ < ε`.
  - Also `a ≠ b`: if `a = b`, then `2 = ‖2x‖ < ε ≤ 2`, which is impossible.
  - So `a` and `b` are adjacent in the Lean graph and have the same colour, a contradiction.
- **Large `ε` (`ε ≥ 2`).** Every two distinct unit vectors satisfy `‖x + y‖ < 2 ≤ ε`, so `B(d, ε)` is complete on
  `S^d`.
  - For `d ≥ 1` the sphere is infinite, so no finite colouring exists.
  - (In any case `B(d, ε) ⊇ B(d, ε')` for `ε ≥ ε'`, so small `ε` suffices.)
- **`d = 0`.** `S^0 = {e, −e}` with `‖e + (−e)‖ = 0 < ε`, so `B(0, ε) = K_2`, which is not 1-colourable, for every
  `ε > 0`.
- **The sphere is never empty**, and `x ~ −x` always holds. So the statement is not trivially true because of empty
  or edgeless graphs.
- **Not vacuous.** Because the input is true, the implications `BorsukGraphBound → …` have real content. It is a
  genuine topological statement: Mathlib has no Borsuk–Ulam theorem, which is why it enters as a named input.

**No v4 theorem silently assumes anything else.**
- The seven new statements have exactly one hypothesis that is not a range or graph datum: `BorsukGraphBound`.
  `stmt_gale` has none.
- `ST20_BU` derives `k ≥ 1` (from `V ≠ W`) and `2k ≤ n` (from disjointness) itself. `critical_BU` gets the same from
  `critical_of_SchrijverBound`.
- `premise_LS`, `premise_ST20` and `SchrijverBound` occur in the new files only as conclusions (Spec4.lean:56, 72)
  and in docstrings. No v4 theorem takes them as hypotheses.
- The only instance arguments are `DecidablePred` (GaleComb.lean:28, 71). They are discharged by `classical`.
- No `variable` carries a hypothesis.
- `#print axioms` reports `[propext, Classical.choice, Quot.sound]` for all seven new declarations. Since
  `ST20_strong_BU` uses `exists_hom`, `uniform_gale`, `gale` and `sign_formula`, those are covered transitively.

### C. Proof soundness and hygiene

**Greps.**
- None of `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, `unsafe`, `implemented_by`, `extern`, `partial`,
  `decreasing_by` or `ofReduceBool` occurs in any of the 32 files. Case-insensitively, the only hit is the comment
  "Axiom check" (SGCritAxioms.lean:3).
- The new files declare no macro, syntax, notation, instance or attribute.

**`set_option`.**
- There are five `set_option maxHeartbeats 1000000 in`, all in unchanged v3 files: SixC.lean:76 and SixD.lean:22,
  186, 277 and 371. They change only a resource limit.
- There is none in the six new files, the root module or the axiom check.

**Sign formula (GaleSign.lean).**
- `exists_prod_multiset_X_sub_C_mul` gives `p = ∏_{r ∈ roots p}(X − r) · q` with `q` free of roots. By the
  intermediate value theorem (`hsgn`), `q` has constant sign, so `c = q(0) ≠ 0` works.
- `prod_sub_sign` gives `sign ∏(x − r) = (−1)^{#{r > x}}`, by induction on the multiset.
- `card_filter_split`, `card_split_at` and `card_le_roots_filter` are correct counting facts about multisets. In the
  last, a finite set of roots has at most as many elements as the roots counted with multiplicity.

**Potential and break counting (Gale.lean:85-300).**
- **Setup.** Let `zero i` be `p(i) = 0` and `pos i` be `(−1)^i p(i) > 0`. At non-vanishing positions,
  `hpos` gives `pos i ⟺ (c > 0 ⟺ N(i) + i even)`.
- **Monotonicity.** For non-vanishing `i < j`:
  - `N(i) = r(i,j) + N(j)`, where `r(i,j)` counts the roots in `(i, j)`; this uses that `j` is not a root.
  - `Zb(i,j) ≤ r(i,j)`, because vanishing positions are distinct roots.
  - `Zlt(j) = Zlt(i) + Zb(i,j)`.
  - Hence `h = N + Zlt` never increases.
- **Drop at breaks.** At a break, every position in `(i, j)` vanishes, so `Zb = j − i − 1`.
  - If `r(i,j)` were `j − i − 1`, then `N(i) + i = N(j) + j − 1`, and the two signs would differ.
  - So `h` drops by at least 1 (`hdrop`).
- **Bounds.** `h(j) ≤ #(roots < j) + #(roots > j) ≤ R`, and `h(j) ≥ Zlt(j) + Zgt(j) = z`. Also `z ≤ R ≤ natDegree ≤ d`.
- **Count.** `card_breaks_le` gives at most `R − z` breaks. So `|G| ≥ (n − z) − (R − z) = n − R ≥ 2k`, where `G` is
  the set of non-vanishing positions that are not breaks.
- **Alternation.** Consecutive elements of `G` alternate in sign, because every non-vanishing position between them
  is a break (`alt_of_not_break`).
- **Conclusion.** `V` (positive) gives `⟪x, x_i⟫ > 0`. `W` (non-positive, non-vanishing) gives `⟪x, x_j⟫ < 0`.
  `gale_stmt` rewrites `⟪−x, x_j⟫ = −⟪x, x_j⟫`.
- I checked every step against the code.

**Breaks and extraction (GaleComb.lean).**
- **`card_breaks_le`.** `h` maps the breaks injectively into `[L, U)`.
  - For breaks `a < b`, the previous non-vanishing position `i` of `b` satisfies `a ≤ i`. So `h b < h i ≤ h a`
    (`aux`).
  - For every break `j`, `h j + 1 ≤ h i ≤ U`.
- **`alt_of_not_break`.** By strong induction, every non-vanishing position in `[g, g')` has the sign of `g`. In
  particular this holds for the last such position before `g'`. If `g'` had that sign, it would be a break.
- **`extract`.**
  - The first `2k` elements of `G`, in increasing order, are consecutive in `G`, so their signs alternate.
  - The two parity classes are `k`-sets, by `sel` and `hcard`.
  - They interlace in both directions by `interlacing_of_alt`. I checked its three cases with `fwd_eq`:
    `t < t'`; `t > t'` with `t + 1 < 2k`; and `t = 2k − 1`, which wraps around to `a_0` and forces `δ = 1`.
  - The classes are disjoint, and they are independent in `C_n` by `cycIndep_of_interlacing`, which uses `n ≥ 2`.
  - They are distinct because they are nonempty and disjoint.

**Compactness (BorsukHom.lean:24-93).**
- `goodSet η` is open: it is a finite union of finite intersections of open half-spaces.
- By `gale`, each point of the sphere has a positive minimal margin. So the increasing family `goodSet (1/(m+1))`
  covers the sphere.
- `IsCompact.elim_directed_cover` then gives one `m`, hence a uniform `η > 0`.
- This replaces the paper's continuity of `f` and its maximum on a compact set. The two are equivalent.

**Priority map and its constants (BorsukHom.lean:97-207).** The constants are consistent.
- **Constants.** The margin is `η`; "available at `x`" means `⟪x, x_i⟫ > η/2` on `V`; and `ε = η/2`.
- **Disjointness.** If `i ∈ φ(x) ∩ φ(y)`, then `⟪x + y, x_i⟫ > η`. But `|⟪x + y, x_i⟫| ≤ ‖x + y‖ < η/2`
  (`hsum`, which uses `‖x_i‖ = 1`).
- **The last resort.** Suppose `φ(x) = V₀`, and take the interlacing edge `VW` with margin `η` at `x`.
  - `V` is available at `x`, so `V = V₀`, because `V₀` is chosen only as a last resort (`hφV₀`).
  - For `j ∈ W`, `⟪y, x_j⟫ ≥ −‖x + y‖ − ⟪x, x_j⟫ > −η/2 + η = η/2`.
  - So `W`, which differs from `V₀` and interlaces with it, is available at `y`. Hence `φ(y)` comes from the first
    tier, and it is neither `V₀` nor a non-interlacing neighbour of `V₀` (`key`).
- **Homomorphism.** The image of an edge is never a deleted pair, in either orientation. Moreover `φ(x) ≠ φ(y)`,
  by disjointness and `k ≥ 1`.
- **Order of priorities.** It is the paper's: first available vertices other than `V₀` that are not non-interlacing
  neighbours of `V₀`, then other vertices except `V₀`, then `V₀`.
- **Margins.** The general requirement is `2t ≥ ε` and `η − ε ≥ t`, where `t` is the availability threshold;
  `t = ε = η/2` meets both. The Lean uses inner-product margins instead of the paper's distances `a`,
  `b = a + ε` and `ε = (√2 − a)/2`. This is equivalent, since `|x − y|² = 2 − 2⟪x, y⟫` on the sphere.

**Chromatic-number glue (FromBU.lean).**
- **`ST20_strong_BU`.** It composes a putative colouring with `φ`, which contradicts `BorsukGraphBound d ε`.
- **`schrijver_BU`.** A vertex `V₀` exists by `exists_vert`, which gets one from Gale's lemma; this is roundabout
  but fine. Then `Colorable.mono_left` along `SGminus_le` applies.
- **`sg_colorable`.** The colouring is `U ↦ min(min U, n − 2k + 1)`, with values in `Fin (n − 2k + 2)`.
  - If both minima are below `n − 2k + 1`, equal colours give a common element.
  - Otherwise `U ∪ W`, of size `2k`, lies in `{n−2k+1, …, n−1}`, which has `2k − 1` elements.
  - It is correct.
- **`ST20_BU`.** `SGminus n k V ≤ SG − VW`, so `SG − VW` is not `(n−2k+1)`-colourable. If the edge were critical,
  then `χ(SG − VW) < χ(SG) ≤ n − 2k + 2`, so `χ(SG − VW) ≤ n − 2k + 1` (`ENat.lt_add_one_iff`), a contradiction.
- **`critical_BU`, `thm12_BU`, `thm13_BU`.** They instantiate `critical_of_SchrijverBound`, `thm12` and `thm13`.
  - Their signatures (Main.lean:105, Five.lean:614, SixE.lean:319) match.
  - The side conditions are right: `2k ≤ 2k+3`, and `k ≥ 3 ⇒ k ≥ 1`.

**Copying.**
- Nothing looks copied from an external library.
- The new files use Mathlib only through named lemmas (`exists_prod_multiset_X_sub_C_mul`,
  `intermediate_value_uIcc`, `isCompact_sphere`, `IsCompact.elim_directed_cover`, `abs_real_inner_le_norm`,
  `Finset.orderEmbOfFin`, `ENat.lt_add_one_iff`, …).
- They carry no foreign license header, attribution comment or naming convention. Their style, comment language and
  proof idioms match versions 1–3.
- I saw no sign of code taken from other Lean libraries.

### D. README v4

- **Statements.** The new section (README:81-102) matches `Spec4.lean`. That covers the definition of `B(d, ε)`, Gale's
  lemma with `⟪−x, x_j⟫ > 0`, `SchrijverBound` for `n ≥ 2k ≥ 2`, the lower bound for `SGminus`, `premise_ST20` for
  all `n, k`, and the three `_BU` theorems.
- **"Files of versions 1–3 unchanged".** True, by `cmp` against the v3 release.
- **The proof sketch (README:180-199).** It matches the code, including the points `(−1)^i γ(i)/‖γ(i)‖`, the potential
  `N(i) + Z(i)`, the count `(d + 2k − z) − (R − z) ≥ 2k`, the uniform margin, the threshold `η/2`, `B(d, η/2)`, the
  priority order and the colouring `U ↦ min(min U, n − 2k + 1)`.
- **Attributions.**
  - Lovász 1983 for Proposition 13 (README:88-90) matches [ST20, ref. 18] (title, journal, volume and year; the
    pages 317-323 are missing).
  - Matoušek's book, Lemma 3.5.1, for the moment-curve points (README:181-183) matches the paper's text at lines
    853-855.
  - The opening paragraph, however, calls Proposition 13 "the graph form of Simonyi and Tardos" (finding 1).
- **"Not formalised" (README:201-206).** The list is accurate. It now names [ST20, Proposition 13] as the named input
  instead of Theorem 20. It could also list the weaker results of Section 4.1 that are not stated separately
  (finding 3).
- **Axiom list (README:104-108).** It names 24 declarations, in the same order as the axiom check and the recorded
  output.
- **Wording.**
  - "Named input" and "with no named input" are used throughout.
  - None of the excluded framing words occurs in the README or in any Lean file.
  - `lake build` occurs only as a suggested command (README:213). The README says that the recorded build did not
    use `lake`.

### E. Build provenance

| current file (sha prefix) | clean compile in a development round | clean full rebuild `out_t30c1` |
|---|---|---|
| `Spec4.lean` (`033b8bb9`) | `out_t30d2`, rc 0, no output (the `out_t30d1` attempt, rc 1, was an earlier version `2638a87b`) | rc 0, no output |
| `GaleSign.lean` (`b5c70692`) | `out_t30d1`, rc 0, no output (imports only Mathlib) | rc 0, no output |
| `GaleComb.lean` (`ac36cfc9`) | `out_t30d3`, rc 0, no output | rc 0, no output |
| `Gale.lean` (`d08ac8c5`) | `out_t30d5`, rc 0, no output | rc 0, no output |
| `BorsukHom.lean` (`6b7fe6e1`) | `out_t30d7`, rc 0, no output | rc 0, no output |
| `FromBU.lean` (`09b0cbc8`) | `out_t30d8`, rc 0, no output (`out_t30d7` built an earlier `a86d4751`, with one deprecation warning at 120:35) | rc 0, no output |
| `SGCrit.lean`, `AxiomsCheck` | `out_t30d8`, rc 0; 24 axiom lines | rc 0; the axiom output is byte-identical to `out_t30d8` |

- **Development rounds.** Each round compiled one or two files with Lean v4.35.0 (`-DautoImplicit=false
  -DrelaxedAutoImplicit=false`), against an object directory that accumulated across rounds.
  - Every file was compiled after the final compile of each of its imports.
- **Clean rebuild.** `out_t30c1` started at 08:46:40 UTC, before this review began. It used a fresh object directory.
  - It compiled all 32 files in 22 waves, all with rc 0. The only output is the 24 axiom lines, each exactly
    `[propext, Classical.choice, Quot.sound]`.
  - All 32 shas in its `RESULTS.txt` match the current files, and its source snapshot is
    `cmp`-identical to the tree.
  - This supersedes the development rounds as the release record (finding 8).

## Findings

**1. SHOULD-FIX. README lines 6-7: Proposition 13 is called "the Borsuk–Ulam theorem in the graph form of Simonyi and
Tardos".**
- *Problem.* Simonyi and Tardos do not claim this form. They state Proposition 13 as "an equivalent form of the
  Borsuk-Ulam theorem (cf. Lovász [18])", and credit the Borsuk graphs to Erdős and Hajnal [5]. The README itself
  cites Lovász (1983) for it at lines 88-90. As written, the opening paragraph credits the graph form to the wrong
  authors, in public text.
- *Fix.* "…are derived here from a single named input: an equivalent form of the Borsuk–Ulam theorem for Borsuk
  graphs (Lovász 1983; Proposition 13 of Simonyi and Tardos), following their Section 4.1."

**2. NIT. README line 5: "The two results that the note cites from the literature for these theorems".**
- *Problem.* The note also cites [ST20, Proposition 21] in the proofs of Theorems 1.2 and 1.3 (`main.tex` lines 206,
  208 and 246-250). The README explains at lines 129-132 that the Lean proofs check the basic colouring directly
  instead. Read alone, though, the opening sentence says that the note cites only two results.
- *Fix.* "The two results from the literature that these proofs use, … (the note also cites [ST20, Proposition 21],
  which the Lean proofs replace by a direct check of the basic colouring)".

**3. NIT. The coverage of Section 4.1 is described loosely: Spec4.lean lines 16-17 and 53, BorsukHom.lean line 4,
and README lines 95, 192-196 and 201-206.**
- *Problem.*
  - `stmt_schrijver` is attributed to [ST20, Proposition 17], and BorsukHom's title says "Propositions 17 and 19".
    But no declaration states Proposition 17, a homomorphism `B(n − 2k, ε) → SG(n,k)`.
  - `schrijver_BU` (FromBU.lean:44-47) applies `ST20_strong_BU` to `SG(n,k)` through `SGminus_le`. This is
    mathematically the README's "the same map gives Proposition 17", so nothing is wrong, but a reader will look for
    a theorem that does not exist.
  - The Lean form of Proposition 19, `SGCrit.exists_hom` (BorsukHom.lean:97), is not named in the README.
  - The "Not formalised" list does not mention Lemmas 14 and 16 and Propositions 15 and 17, the weaker forms that
    are not stated separately.
- *Fix.*
  - Retitle BorsukHom "([ST20, Proposition 19], which contains Proposition 17)".
  - At Spec4.lean:17 and 53, write "([ST20, Proposition 17]; obtained here from Proposition 19)".
  - In the README's `BorsukHom.lean` bullet, name `SGCrit.uniform_gale` and `SGCrit.exists_hom`.
  - Add to "Not formalised": "[ST20, Lemmas 14 and 16 and Propositions 15 and 17] as separate statements (they are
    weaker forms of Lemma 18 and Proposition 19)".

**4. NIT. Spec4.lean lines 18-19 and 62-64, and README lines 96-99: "Theorem 20, second part" is stated as a lower
bound only.**
- *Problem.* Theorem 20 says that the chromatic number of the remaining graph "is still `n − 2k + 2`".
  `stmt_ST20_strong` states only that there is no proper `(n − 2k + 1)`-colouring. The matching upper bound follows
  at once from `sg_colorable` and `SGminus_le`, both proved in FromBU.lean, but no declaration states the equality.
  The docstrings describe the Lean statement exactly; only the label "second part" claims more.
- *Fix.* Add, at Spec4.lean:62 and in the README: "(the lower bound; the upper bound `χ ≤ n − 2k + 2` follows from
  `sg_colorable` and `SGminus_le`)". A one-line corollary stating the chromatic number would also do, but it would
  need a rebuild and is not necessary.

**5. NIT. Two harmless generalisations are not flagged: Spec4.lean lines 10-11, 30-31 and 44-46, and README lines
85-87 and 91-93.**
- *Problem.*
  - (a) `borsukGraph` requires `x ≠ y`, which Definition 7 does not. This matters only for `ε > 2`, where the literal
    definition has loops (section A). The docstrings present "two distinct points" as if it were part of
    Definition 7.
  - (b) `stmt_gale` holds for every `d ≥ 0`, while Lemma 18 is printed for `d, k > 0`. The case `d = 0` is true, and
    Proposition 19 needs it for `n = 2k`.
- *Fix.*
  - (a) Add: "Definition 7 has no distinctness condition. It changes nothing for `ε ≤ 2` and only removes the loops
    that the literal definition has for `ε > 2`."
  - (b) Add: "for every `d ≥ 0` (Lemma 18 is stated for `d > 0`; the case `d = 0`, used by Proposition 19 for
    `n = 2k`, is included)".

**6. NIT. Attribution details: Spec4.lean line 13, and README lines 88-90 and 181-183.**
- *Problem.*
  - "Gale's lemma in the form of Schrijver and Ziegler" is loose. Simonyi and Tardos attribute Lemma 16 to
    Schrijver. For Lemma 18 they say that the proof of Lemma 3.5.1 in Matoušek's book "(attributed to an observation
    by Ziegler) explicitly shows this stronger form".
  - The README's Lovász reference lacks the pages (317–323). The reference to Matoušek's book lacks the series,
    publisher and year (Universitext, Springer, 2003).
- *Fix.*
  - Spec4.lean:13: "(the strong form of Gale's lemma shown by the proof of Lemma 3.5.1 in Matoušek's book, which is
    attributed there to an observation of Ziegler)".
  - Complete both references in the README.

**7. NIT. Spec4.lean lines 5, 12 and 38, and SGCrit.lean line 18: "version 4" is ambiguous.**
- *Problem.* "Statements of version 4" and "the named input of version 4" refer to version 4 of the Lean record. In
  Spec3.lean:6, "(version 3)" refers to the note, and the note stays at version 3. A reader may look for a version 4
  of the note. README:14 already says "Version 4 of this record".
- *Fix.* "version 4 of this Lean record (the note is unchanged, version 3)" at Spec4.lean:5 and SGCrit.lean:18.

**8. NIT (process). README lines 208-218: the build record and waves must come from the clean rebuild.**
- *Problem.*
  - The development rounds compiled files one or two at a time, against an accumulating object directory.
  - Several rounds failed or warned on earlier versions: `out_t30d1` (Spec4, rc 1), `out_t30d2` (GaleComb, rc 1),
    `out_t30d4` (Gale, rc 1), `out_t30d6` (BorsukHom and FromBU, rc 1) and `out_t30d7` (FromBU, one deprecation
    warning).
  - The request's list of rounds omits `out_t30d2`, which is where the current `Spec4.lean` compiled. It also lists
    `out_t30d7` for FromBU, but that round built an earlier version.
  - The claim "with no errors and no warnings (compiler output in `build_final/`)" is supported only by
    `out_t30c1`.
- *Fix.*
  - Package `out_t30c1` as `build_final/`, with its 32 `.out` files and `RESULTS.txt` (sha `37c4c74d…`).
  - Write its 22 waves into `lean/BUILD_ORDER.txt` and into `__WAVES__`:
    - 1: Spec, GaleSign
    - 2: Basic, Spec2
    - 3: Structure, Spec3
    - 4: Count, Spec4
    - 5: Key
    - 6: Special
    - 7: Colouring, Example
    - 8: Main
    - 9: Lemma51
    - 10: Arc, Lemma61
    - 11: Five, GaleComb
    - 12: Arc6, Gale
    - 13: Six, Lemma62, BorsukHom
    - 14: SixTools
    - 15: SixA
    - 16: SixB
    - 17: SixC
    - 18: SixD
    - 19: SixE
    - 20: FromBU
    - 21: SGCrit
    - 22: AxiomsCheck
  - I checked that this order respects every import of the new files.

## Verdict

**SOUND WITH FIXES.**

- **Statements.**
  - `borsukGraph` and `BorsukGraphBound` are Definition 7 and Proposition 13. The added `x ≠ y` matters only for
    `ε > 2`, and it makes the input at most stronger and still true.
  - `stmt_gale` is Lemma 18, with the same hemisphere convention, extended to `d = 0`.
  - `stmt_schrijver` is `SchrijverBound` from the input.
  - `stmt_ST20_strong` is the lower-bound half of Theorem 20's second part, which is the substantive half.
  - `stmt_ST20` is `premise_ST20` for all `n, k`.
  - The three `_BU` statements are the v1–v3 theorems with the single named input.
  - Nothing is vacuous.
- **Named input.** `BorsukGraphBound` is a true classical theorem, an equivalent form of Borsuk–Ulam. I checked the
  cases `d = 0` and large `ε` above. It is the only named input of every v4 theorem. The axioms are the standard
  three.
- **Proofs.** The sign formula, the potential and break counting, the extraction of the interlacing edge, the
  compactness step, the priority map (its constants are consistent) and the chromatic-number glue, including
  `sg_colorable`, are all sound. There is no `sorry`, `admit`, `axiom` or `native_decide`, and there are no new
  `set_option`s. Nothing looks copied.
- **Fixes.** Counts by class: BLOCKING 0, SHOULD-FIX 1, NIT 7. None concerns the soundness or faithfulness of the Lean
  statements. Finding 1 (attribution in the README's opening paragraph) should be fixed before release; the others
  are nits.
