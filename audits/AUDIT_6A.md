# AUDIT_6A: Theorem 1.4, second sentence, d = 5 (SG(9,2), edge {1,5}{3,7}): Lean modules Rup, D5WGen, D5WSteps, D5WCheck, D5WSem, SpecE, D5W

Independent review, 2026-12-23 (UTC). Request: the review request of this version.

**Result:** SOUND WITH FIXES. BLOCKING 0, SHOULD-FIX 2, NIT 5. The two final theorems prove what the note claims, with
no named input, and the checker is sound. The fixes concern one wrong lemma docstring and the build record.

## Header

### Method

- **Read-only.** I did not build anything or run Lean, lake or any compiler, and I used no network. The only program
  I ran was the request's script, in the prescribed form:
  the clause-list check script (Python, under a memory and time limit) on the DIMACS file of the instance.
  - Output (rc 0): `OK: 1322 clauses equal as sets of literals, in order (1322 also in literal order); 27 at-least-one, 1290 edge (215 edges), 5 unit`.
  - Everything else used `cat`, `sed -n`, `grep` on named files, `wc` and `sha256sum`.
- **Read in full:** every new or changed module except the numbers of `D5WSteps`. For `D5WSteps` I read the header and
  the tail. A line-pattern check of all 165 lines shows 144 `.add` lines, 4 `.del` lines and nothing else.
- **Definitions in the statements:** read in `Spec.lean`, `Spec2.lean` and `SpecD.lean`; for `FromBU.lean`, only the
  statement of `sg_colorable` (l. 52).
- **The note:** lines 1–100 and 330–360 of `main.tex`.
- **Build outputs:** development build 8, development build 6, and development build 5, the last for the `SpecE` build; see S2.
- **Mathlib:** the statements of `chromaticNumber_le_of_forall_imp`, `chromaticNumber`, `Colorable` and
  `deleteEdges_adj` in the reference Mathlib. It is at the pinned rev `56a005855ea1…`, the same as the lakefile.
- **Hand checks:**
  - the 27 masks of `vm`;
  - the indices of V, W and the clique;
  - the edge count 27·16/2 = 216;
  - the interlacing witnesses;
  - a counterexample for S1.
- **A file changed during the audit.** `SGCrit/SpecD.lean` changed on disk at 21:09:23 UTC, after I first read it.
  Both versions were reviewed; the diff is docstring lines 30–32 only (see S2).
  - Final hash snapshot: 21:12:25 UTC, re-checked for SpecD, D5WSem and Rup at 21:15 UTC.

### sha256 of the files read

Lean, under the Lean tree (`lean/` in this release):

| File | sha256 |
|---|---|
| SGCrit/Rup.lean | 3a7d2fcaad7282b6708b2419d73efd76ca0d61028141f4a8c9c3ae30fa56d531 |
| SGCrit/D5WGen.lean | ced9dff94f623f2b909a4f4e099bac5b5f7aaeb2e0f61ded5c218d28ea96b03e |
| SGCrit/D5WSteps.lean | d3a79647b28e8381dea2b03ffb2c225a98022c2c47ee7d6a66f17c07af52582d |
| SGCrit/D5WCheck.lean | c7aad4b2758d068d0d3bcc65977d625dde32f6b3bdd71da62970e914a236ecb7 |
| SGCrit/D5WSem.lean | f15d986f0d162c7aec87e1c8acf19aca1694d241c1e359541240f9859cd4ede5 |
| SGCrit/SpecE.lean | 2b67fd193d70d8ae243e5824519cbb09f724856dcfd478aec4a60f514572e192 |
| SGCrit/D5W.lean | fa1137f60ad0c2d5f3175066481b450a2db591b18d4385dcd2da754a8daa1a36 |
| SGCrit.lean | 54b931382037f9d5a53773ce7d671e965f0201089f53d0b0d8ec09bcee42229b |
| AxiomsCheck/SGCritAxioms.lean | 40857295a0b44a3355abc28ea796295ca2290bdc1a61746a1fb78a83902a2d8b |
| SGCrit/Spec.lean | 8afebd3c340c5df6f4e3bda7fb66440d2914005bc6c6111280345d5d9b5c821a |
| SGCrit/Spec2.lean | dde249f8c566d788b3ab2d2b44c3f1b40609d195887dacb1ebb07efcf96422e3 |
| SGCrit/SpecD.lean, current (changed 21:09:23 UTC) | 3bf85974db96cc524cd3a683527d04c321dea4c3338479238a302e53e46918e9 |
| SGCrit/SpecD.lean, as first read | b92e2235955ecb56c09f394d9f40823f504553bec18b167de06be4852eb91162 |
| SGCrit/FromBU.lean (statement of `sg_colorable` only) | 7a46684213039f0bb2a131584d203fe144cc891120b851b14e2a98bd9c2579f7 |
| lakefile.toml | ff95dab9ba60dcfad1a263599a4efac3c0843c873a8d57f5156a9c959e383ce4 |
| lean-toolchain (`v4.35.0`) | ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c |

Note, data, scripts and request:

| File | sha256 |
|---|---|
| the `main.tex` of version 4 of the note (as in its SHA256SUMS, l. 142) | 208af824da8b70f1752e66e0910c730299c4e71f4839f5ee403086b77cf9ea0c |
| the checksum list of version 4 of the note (grep only) | ad3920e1bb55dc1bb8aaa2e894e347a2bd4b35d3b8078e956bd1197e95d3d351 |
| the ancillary files of version 4 of the note: contraction/certs/witness_unsat/cnfs_audit1/d5_k2_V1-5_W3-7.cnf (hash only) | 65d7a39853fb3ba0758fb9a42f7457bb0df1dae21013b4d385f9bbd1f33233c6 |
| the DIMACS file of the instance (same file) | 65d7a39853fb3ba0758fb9a42f7457bb0df1dae21013b4d385f9bbd1f33233c6 |
| the LRAT file (counts, first and last lines) | 6875426a3ec357eb9ba91ebbb38992c97f86a8f0a1cd305a2153ebe279a605ac |
| the README of the instance files (first 40 lines) | 425d3c664ea80e36363731bc6f0bb3bd3c28fd520b6717381e0869bb6c7cae2d |
| the clause-list check script | 07b1f4cabe92750f250dd8ee2c5b3d06561f9162c23027e10a09306704c126b2 |
| the emission script | e5693b2a32471565455429440a0beb4e2a769704237ac48b7db76e016a05d286 |
| the review request | b36a22d758b5af653a54a8f52278ba86885bb1fd31d6ab2c70758720a6425c4c |
| `audits/AUDIT_5C.md` (grep only) | 62f39f057e0c40fe8fd0802c0174f3595af5bbce41bcdecb2df1464ba7a88620 |

Build outputs, under the build records:

| File | sha256 |
|---|---|
| development build 8: RESULTS.txt | 258ac3bb40657dc94563a639080c409c35fa664e3a859857c95b1487839f7e27 |
| development build 8: AxiomsCheck_SGCritAxioms.out | ba813dde9b37695bf026d872a5112f4e55443d425ee14a1903419d684a2ea737 |
| development build 8: SGCrit_{Rup,D5WGen,D5WSteps,D5WCheck,D5WSem,D5W}.out and SGCrit.out (all empty) | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| development build 8: SGCrit_D5WCheck.time | 208d49dfaed0c2d5bc770d4093ebdcd4aa47abd8d57623807795bb43934e6a56 |
| development build 8: SGCrit_D5WSem.time | 19fe70719aa01a52533a63107761c5cd9ae0393f8bf8e100cff94f31e339de20 |
| development build 8: SGCrit_Rup.time | 9c04b7e10d16108a204992e483eedb205666b9ca601fb0584397398b11df2cd6 |
| development build 8: SGCrit_D5WGen.time | da2478f4789dfefaeb3e714f9966a3f0b464184784d6bc5cc54227a41ab1264e |
| development build 8: SGCrit_D5WSteps.time | 3672b394100a52d45e0d8f6e514279f914dc9ba3a7e75466f85399f6d95c48d4 |
| development build 8: SGCrit_D5W.time | 5b935fd243567ce05201eacba4373e066d7339169191f1537198a3587fbb97e7 |
| development build 8: SGCrit.time | 6f495b629236d8dc53b2825aa07baf6eb646260cbcf1d61ba29eed6cd3f99db8 |
| development build 8: AxiomsCheck_SGCritAxioms.time | 4c933ec78629a650576173064ea71990c4188d74313117cfb7a91129b24cff82 |
| development build 8: checksums of the built sources | 34f861abf261768a03e92c92269efdee03c811131a2dde1cb8b856bd6f6dd591 |
| development build 6: RESULTS.txt | 990511b72888c72c53d89a108777e20465dd0fd5aa6a6bd302761af0f4b92c80 |
| development build 6: SGCrit_D5WCheck.time | 1f3ff3bafcf5fb3d186ff84921d9999ab04177516e74f5c8f26cba967dc73d71 |
| development build 6: SGCrit_D5W.out, SGCrit_D5WSem.out, SGCrit_Rup.out (earlier sources, superseded) | b387d293…, 903a938c…, 36a75c91… |
| development build 5: RESULTS.txt | 7be4e35c03837311850175185c767c67cdefc07b3c4f7500eae5923b15609a1d |
| development build 5: SGCrit_SpecE.out (empty), SGCrit_SpecE.time | e3b0c442…, fe35840218662bcc7fcaac997f55bea2abcd0ee100d3bf7f07d9cab0fe84189b |
| the result lists of development builds 0-4 and 7 (grep for SpecE only) | ce40a6cb…, f0bdbc42…, d9c9870d…, dfc74858…, 5462f62e…, 1831ad9c… |

Reference Mathlib, under a Mathlib checkout at that commit, grep only:

| File | sha256 |
|---|---|
| lake-manifest.json (mathlib rev `56a005855ea17e0b0958f73ec801ae140b0a1679`) | 052c88e2e488e0259f0c6fe6ace8a18ccb7802bb8d1f1a46e3d8bc3f86d7623c |
| …/Mathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean | 9a803967ff799b1d5d47ecb14b1028e59436c7dbf5fdd3ad6071b7ca7cd71549 |
| …/Mathlib/Combinatorics/SimpleGraph/DeleteEdges.lean | 839ea429c23ffbee58297e1f6570a929055a30144680f7550af10154cafc74f2 |

### Build provenance

- **Final run (development build 8) (20:59:43–21:00:27 UTC):**
  - Its manifest lists 8 files, and all 8 equal the current files byte for byte.
  - Every `.out` file is empty and every rc is 0.
  - The `lean` command lines carry only `-DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false --threads=1`,
    so no kernel-skipping option is set.
- **`SpecE.lean`** is not in that manifest. The same bytes (2b67fd19…) compiled with no messages in development build 5.
- **`SpecD.lean`** has no build record in either version (see S2).
- **Axiom report.** All 57 lines report exactly `[propext, Classical.choice, Quot.sound]`. This includes the five new
  lines: `RUP.unsat_of_run`, `D5W.cnf_unsat`, `D5W.not_critical_of_unsat`, `d5_edge` and `thm14_second_5`. There is no
  `Lean.ofReduceBool` and no `sorryAx`.

## A. Checker soundness (`SGCrit/Rup.lean`)

**Verdict on A:** `unsat_of_run` is correct, and its statement is exactly what is needed. No malformed proof can make
`run` return `true` for a satisfiable clause list with nonzero literals.

- **`litTrue` (l. 19).** `0 < l ↦ a |l|`, otherwise `!a |l|`. This is the DIMACS convention: `v` means variable `v` is
  true, and `-v` means it is false.
  - The only defect is the literal `0`: `litTrue a 0 = litTrue a (-0) = !a 0`, so for `0` negation is not the
    complement. `litTrue_neg` (l. 67) therefore needs `l ≠ 0`.
  - This is why `unsat_of_run` has the side conditions `hnz` (input clauses) and `stepsNZ` (added clauses). Both are
    discharged by `decide +kernel` (`cnf_nz`, `steps_nz`).
  - Literals of `tau` never need to be nonzero: they are negations of nonzero literals or literals of database clauses.
- **`find` (l. 25).** Returns the first clause with the identifier. `find_mem` uses only membership. A reused identifier
  can only shadow an older clause by a newer one, and every database clause is implied, so this is harmless.
- **`propagate` (l. 41).**
  - The filter keeps the literals `l` with `-l ∉ tau`.
  - `[]` means a conflict, so success.
  - `[l]` means `l` is assumed and propagation continues.
  - Two or more remaining literals, a missing hint, or running out of hints without a conflict all mean failure. These
    cases are conservative.
  - **Soundness argument (`propagate_sound`).** Let `a` satisfy every database clause and every literal of `tau`.
    - The literals removed by the filter are false under `a` (`litTrue_neg`, using nonzero database literals).
    - The clause has a true literal, which survives the filter. So the filter is not `[]`.
    - If the filter is `[l]`, then `l` is that true literal, so the extended `tau` is still true.
  - Tautologies and duplicate literals are harmless: duplicates lead to failure.
  - A hint clause whose one surviving literal is already in `tau` (a satisfied clause) is accepted as "unit". Re-adding
    the literal is harmless (NIT N5).
- **`rup` (l. 53).** Starts from `tau` = the negated clause. `rup_sound` shows the clause is true under every `a` that
  satisfies the database; this needs the clause's literals to be nonzero.
- **`run` (l. 62).**
  - An `add` step must pass `rup`. If its clause is empty, the run succeeds. Otherwise `(i, c)` is prepended to the
    database and the run continues.
  - `del` is ignored. This is sound because every kept clause remains implied by the input.
  - `[]` gives `false`, so a proof that never adds the empty clause fails.
  - The empty clause must itself pass `rup`; `rup_sound` then gives `clauseTrue a [] = true`, which is impossible.
  - `run_sound` is a correct induction on the steps that carries the two database invariants.
  - RAT steps are not expressible: hints have type `ℕ`. The emission script rejects negative hints, rejects zero
    literals, and requires increasing identifiers.
- **`numbered` (l. 180).** Gives identifiers `1, …, n` in list order, matching DIMACS. Soundness uses only
  `mem_numbered`, so any numbering would be sound.
- **`unsat_of_run` (l. 191).** Its conclusion is `∀ a : ℕ → Bool, ¬ ∀ c ∈ cs, clauseTrue a c = true` (`a` is a
  parameter), which is the required statement. Its hypotheses are three closed Boolean facts, proved in `D5WCheck`.
- **Kernel evaluation.**
  - `run`, `propagate`, `find` and `stepsNZ` are structurally recursive.
  - `decide +kernel` has the kernel evaluate the `Decidable` instance and check the proof. It adds no axiom, as the
    report confirms.
  - `cnf_unsat` applies `unsat_of_run` to exactly `cnf` and `steps` of namespace `SGCrit.D5W`, so the kernel evaluated
    the generated clause list.
  - Data check: `D5WSteps` matches the LRAT file. Both have 144 additions and 4 deletions, first step
    `1323 [-37] [1318, 220]` and last step `1466 [] [1449, 1450, 537]`. The clause identifiers continue after the 1322
    input clauses.

## B. Encoding (`SGCrit/D5WGen.lean`)

**Verdict on B:** `cnf` says what the docstrings claim. All five properties asked about hold.

- **`vm` (l. 18).** Checked by hand.
  - It is exactly the 27 two-element subsets `{i < j}` of `Fin 9` with `j - i ∉ {1, 8}`. There are 6+6+5+4+3+2+1 = 27,
    each listed once, in lexicographic order. The script also asserts this order.
  - Index 2 = 17 = {0,4} (V); 14 = 68 = {2,6} (W); 6 = 10 = {1,3}; 13 = 36 = {2,5}; 26 = 320 = {6,8}.
  - In Lean, `vm_ok` proves that each mask is a cyclically independent 2-set.
- **Variables.** `lit v c = 6v + c + 1`, which ranges over 1..162 (header `p cnf 162 1322`).
- **`edgeOK` (l. 27).**
  - For distinct 2-sets, disjoint masks ⇔ disjoint sets ⇔ adjacency in `SG(9,2)`, because disjoint nonempty sets are
    distinct.
  - Together with `u < w` and the exclusion of `{17, 68}`, `edgeOK` holds exactly for the edges `{u, w}`, `u < w`, of
    `SG(9,2) − VW`.
  - Count: every vertex meets 6+6−1 = 11 vertices, so it has degree 16. That gives 216 edges, and 215 after removing VW.
    The script reports 215.
  - The second exclusion `(68, 17)` is redundant given `u < w`. It is harmless.
  - `edgeOK` is also true for some out-of-range indices, because `getD` returns 0. That is irrelevant: `edgeCl` ranges
    over `range 27` only.
- **`unitCl` (l. 41).** The clauses are `[13], [85], [38], [81], [160]`: V (vertex 2) and W (vertex 14) get colour 0,
  and vertices 6, 13, 26 get colours 1, 2, 3.
  - V = {0,4}, {1,3}, {2,5} and {6,8} are pairwise disjoint, and none of the six pairs is {V, W}. So they form a clique
    of `SG(9,2) − VW`.
  - `col_ne` proves these six adjacencies in Lean, via `decide +kernel` on `edgeOK`.
- **Comparison with the DIMACS file.** The script shows that `cnf` equals the DIMACS file clause by clause, in order and
  in literal order. That file is byte-identical (sha256 65d7a398…) to the one in the ancillary data of version 4 of the note
  (`SHA256SUMS`, l. 55).
- **What soundness actually uses.** The Lean argument uses only two facts about the encoding, and both are proved in
  Lean:
  - every edge clause comes from an edge of `G − e` (`adj_of_edgeOK`);
  - the six clique adjacencies.
  - Completeness of `vm` and `edgeOK` is not used: a weaker clause list would only give a stronger unsatisfiability
    result. So the docstring claims, which are true, are not load-bearing.
- **No at-most-one clauses.** `cnf` has none, so it is equisatisfiable with the colouring statement: choosing any true
  colour for each vertex gives a proper colouring. "`cnf` says that … has a proper colouring" is therefore accurate.
- **Remark on the request's parenthetical.** The request says "the soundness of the symmetry breaking does not depend on
  this". Mathematically, fixing colours 1, 2, 3 on top of V's colour 0 is justified only because the four vertices form
  a clique. Formally that does not matter, because `col_ne` proves the clique property. See N4.

## C. Semantics (`SGCrit/D5WSem.lean`)

**Verdict on C:** the semantic lemmas are correct, and "not critical" is correctly derived without any lower bound on
`χ(G)`.

- **`asg` (l. 105).** For `n = 6v + c + 1` with `c < 6`, `asg C n = (colAt C v == c)` (`litTrue_lit`).
- **`cnf_sat` (l. 137).** Correct for each block of clauses:
  - At-least-one clauses: the literal `lit v (colAt C v)` is true.
  - Edge clauses: `adj_of_edgeOK` gives adjacency in `G − e`, so the colours differ (`edge_true`).
  - Unit clauses: true by the five hypotheses.
- **`ren` / `ren_spec` (l. 174–182).** `ren` is a product of four swaps, so it is a permutation. `decide +kernel`
  checks the 6⁴ = 1296 cases with distinctness hypotheses.
- **`col_ne` (l. 186).** Suppose `C V0 = C W0`.
  - The six clique facts give distinct colours `c0, …, c3`.
  - The renamed colouring `ren ∘ C` is proper because `ren` is injective. It gives V colour 0, W colour 0 (because
    `C W0 = C V0`), and the clique colours 1, 2, 3.
  - `cnf_sat` then yields a satisfying assignment, which contradicts `hu`.
- **`colorable_of_del` (l. 217).**
  - Case `m ≤ 6`: `Fin.castLE hm ∘ C` is a proper 6-colouring, so `col_ne` gives `C V0 ≠ C W0`. Then `C` itself is
    proper on `SG(9,2)`: the pair `s(V0, W0)` is handled by `hne`, and every other edge is an edge of `G − e`
    (`deleteEdges_adj`).
  - Case `m ≥ 7`: `sg_colorable 9 2` gives `Colorable (9 − 4 + 2) = Colorable 7`, then `.mono`.
  - The statement is correct. Its docstring is not (S1).
- **`not_critical_of_unsat` (l. 237).** Uses `chromaticNumber_le_of_forall_imp`
  (Mathlib `Coloring/Vertex.lean:393–395`: `(∀ n, G'.Colorable n → G.Colorable n) → G.chromaticNumber ≤ G'.chromaticNumber`)
  with `G' = G − e`, then `not_lt.mpr` in the linear order `ℕ∞`.
- **No lower bound on χ(G) is needed, and none is used.**
  - The sets `{n | (G − e).Colorable n}` and `{n | G.Colorable n}` coincide: for `n ≤ 6` by `col_ne`, and for `n ≥ 7`
    because both graphs are colourable.
  - Hence `χ(G) ≤ χ(G − e)` whatever `χ(G)` is.
  - The note justifies its d = 6, 7 instances by `χ = d + 2` (main.tex l. 348). The Lean argument for d = 5 avoids that
    bound, and is strictly stronger in this respect.

## D. Statements (`SGCrit/SpecE.lean`, `SGCrit/D5W.lean`)

**Verdict on D:** both statements are faithful to the note, nothing is weaker, and the claim "with no named input" is
correct.

- **The note's text** (main.tex):
  - l. 76 (Theorem 1.4, second sentence): "For k = ⌊d/2⌋ some interlacing edge of SG(2k+d,k) is not critical".
  - l. 348: for d = 5, k = 2, the edge {1,5}{3,7} of SG(9,2) is not critical (also l. 65).
  - l. 41 and l. 43 give the definitions: SG(n,k), "critical" is `χ(G−e) < χ(G)`, and "interlacing" means the
    elements alternate along C_n.
- **`stmt_thm14_second 5`.**
  - With `5 / 2 = 2` and `2·2 + 5 = 9`, it is
    `∃ V W : SGVert 9 2, Adj V W ∧ Interlacing V.1 W.1 ∧ ¬ IsCriticalEdge (SG 9 2) s(V, W)`.
  - `thm14_second_5` restates this by `show`, which is accepted only up to definitional equality.
  - This is exactly the d = 5 case of the second sentence.
- **`stmt_d5_edge`.**
  - It fixes `V.1 = {0,4}` and `W.1 = {2,6}`. These are the note's {1,5} and {3,7} under `i ↦ i − 1`, which is a
    relabelling of C_9. Since `SGVert` is a subtype, this determines the edge.
  - `d5_edge` uses the same `V0, W0` in every conjunct.
- **Definitions match the note.**
  - `SGVert` is the independent k-subsets of C_n (`cycSucc` modulo n).
  - `SG` adjacency is distinct and disjoint.
  - `IsCriticalEdge` uses Mathlib's `ℕ∞` `chromaticNumber` and `deleteEdges {e}`.
  - `Interlacing` (Spec2) is equivalent to alternation for edges: each of the k arcs between consecutive elements of X
    contains an element of Y, hence exactly one.
  - For {0,4}, {2,6} it is witnessed directly (0 V, 2 W, 4 V, 6 W). The `fwd` values are 2 < 4, 2 < 5, 2 < 4, 3 < 5.
- **The statements are not vacuous.**
  - `Adj V W` is included, so `deleteEdges` actually deletes an edge.
  - `Interlacing` is not trivially true: {0,2},{4,6} fails it.
  - Other edges of SG(9,2) are critical, so `¬ IsCriticalEdge` is a real claim.
- **"With no named input" is correct.** `d5_edge` and `thm14_second_5` are closed terms of hypothesis-free
  propositions. Neither `premise_LS` nor `BorsukGraphBound` appears, and the axioms are the standard three.
- **Nothing is weaker than the note.** Only d = 5 is formalized; d = 6, 7 are documented as not formalized
  (`SGCrit.lean:52–53`; current `SpecD.lean:30–32`).

## E. Hygiene

**Verdict on E:** clean, apart from the docstring issues listed below.

- **Forbidden constructs.** I grepped the eight new or changed modules for: `sorry`, `admit`, `axiom` (only
  `#print axioms` lines matched), `native_decide`, `set_option`, `macro`, `elab`, `syntax`, `notation`, `attribute`,
  `instance`, `@[`, `implemented_by`, `extern`, `unsafe`, `partial`, `opaque`, `run_cmd`, `#eval`, `Lean.`,
  `ofReduceBool`, `debug`. There were no hits.
- **Imports** are plain.
- **`D5WSteps`** is pure data.
- **Wording.**
  - Docstrings use "named input" and "with no named input". None uses "unconditional", "premise-free" or
    "named premise".
  - No docstring cites a path, an internal document or a tool. LRAT and DIMACS are format names. `D5WSteps` cites the
    proof file only by its sha256 prefix `6875426a3ec357eb…`, which matches the LRAT file.
- **Docstring accuracy.** Accurate except S1 and the nuance in N1.
- **Resolved during the audit.** As first read, `SpecD.lean:30–32` said the second sentence "is not formalized here: for
  `d = 5` it is [ST20, Theorem 26]". That was stale after this round. The 21:09 edit corrected it, and the new text is
  accurate: stated in `SpecE`; d = 5 proved in `D5W`; d = 6, 7 not formalized. See S2 for the build consequence.

## Findings

### BLOCKING

None.

### SHOULD-FIX

**S1. `SGCrit/D5WSem.lean:215–216`: the docstring of `colorable_of_del` states something false.**

- *Problem.*
  - The docstring says: "If `cnf` is unsatisfiable, every proper colouring of `SG(9,2) - VW` with `m` colours is a
    proper colouring of `SG(9,2)`."
  - The theorem states only `(G − e).Colorable m → G.Colorable m`. The "same colouring" reading holds only for `m ≤ 6`.
  - For `m ≥ 26` the docstring's claim is false. Give W the colour of V and every other vertex its own colour. This is
    a proper colouring of `G − e`, because V and W are not adjacent there, and it uses 26 colours. It is not a colouring
    of `G`.
  - The module docstring (l. 14) and `D5W.lean` correctly say "at most `6`".
- *Fix.* "If `cnf` is unsatisfiable and `SG(9,2) - VW` has a proper colouring with `m` colours, then so does
  `SG(9,2)`: for `m ≤ 6` the same colouring works (`col_ne`), and for `m ≥ 7` use `sg_colorable`."

**S2. `SGCrit/SpecD.lean` (now 3bf85974…): changed after the final build, with no build record.**

- *Problem.*
  - SpecD changed at 21:09:23 UTC, after the final build (development build 8) (which ended 21:00:27). The change is docstring
    lines 30–32 only; the rest of the file is identical to b92e2235…, which I read first. The new text is accurate.
  - Neither version is in any manifest of these builds. Development build 8 lists 8 files without SpecD or SpecE, and `SpecE` was built in
    development build 5.
  - So the request's "every module compiles with no messages" does not cover the current SpecD.
  - Docstrings are stored in the olean, so the edit also invalidates the oleans of the modules that import SpecD.
    `SpecE` and `Thm14` import it directly; `D5W`, the Theorem 1.4 modules, `SGCrit` and `AxiomsCheck` depend on it
    transitively.
  - There is no soundness impact.
- *Fix.*
  - Run one fresh build of the library (SpecD and all its dependants), with `SpecD.lean` and `SpecE.lean` in the
    manifest.
  - Confirm empty outputs and the same axiom report, then freeze with these hashes.

### NIT

**N1. `SGCrit/D5WSem.lean:16` and `:236`: "with no named input" on a theorem that has a hypothesis.**

- *Problem.* "With no named input" is attached to `not_critical_of_unsat`, which has the explicit hypothesis `hu` (cnf is
  unsatisfiable). This is correct in the record's terminology: `hu` is not a named input, and `cnf_unsat` discharges it.
  But a reader may take it as hypothesis-free.
- *Fix.* "(no named input; the hypothesis is discharged by `cnf_unsat` in `SGCrit.D5WCheck`)".

**N2. The clause-list check script, line 2: the script names the wrong module.**

- *Problem.* The docstring says the clause list is "generated in SGCrit/D5WCheck.lean". It is generated in
  `SGCrit/D5WGen.lean`.
- *Fix.* Replace the module name.

**N3. Request and build record: the D5WCheck timing.**

- *Problem.* "D5WCheck takes about 23 s" comes from development build 6: 22.72 s user, 23.75 s wall. That run used an earlier
  `Rup.lean` (fadf75ce…). The final run development build 8 took 26.50 s wall and 25.49 s user, with 3.84 GB maximum RSS.
- *Fix.* Cite the figures of development build 8.

**N4. Request wording.**

- *Problem.*
  - The request says "the two Python scripts named below" but names one.
  - Its parenthetical on the clique is imprecise: mathematically, the symmetry breaking does depend on the clique.
- *Fix.* Correct both in the request or in later requests. Neither affects the Lean.

**N5 (optional). `SGCrit/Rup.lean:39–40`: precision of the `propagate` docstring.**

- *Problem.* "Unit" there means exactly one literal whose negation is not assumed. That literal may already be assumed,
  in which case the hint clause is satisfied. Accepting it is harmless, but differs from the usual meaning of "unit".
- *Fix.* "… or has exactly one literal whose negation is not assumed (that literal is then assumed; it may already be)".

## Verdict

**SOUND WITH FIXES.**

- `SGCrit.d5_edge` and `SGCrit.thm14_second_5` prove, with no named input and only the standard axioms, exactly the
  case d = 5 of the second sentence of Theorem 1.4: the interlacing edge {1,5}{3,7} of SG(9,2) is not critical.
- The checker `SGCrit.RUP.run` / `unsat_of_run` is sound for every input with nonzero literals.
- The encoding is generated in Lean and its load-bearing properties are proved in Lean. It also equals the note's
  ancillary DIMACS file.
- The derivation of "not critical" needs no lower bound on χ.
- Before freezing: correct the `colorable_of_del` docstring (S1), and rebuild after the SpecD docstring edit, recording
  SpecD and SpecE in the manifest (S2).
