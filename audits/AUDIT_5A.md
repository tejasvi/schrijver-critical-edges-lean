# Audit LEMMAC-1: SGCrit, the contraction lemma (Lemma C') against the author's draft of it ("the contract"), version 3

**This is an independent, read-only review.** It started at 2026-12-23 10:12:11 UTC. The final checksum pass was at
10:21:47 UTC; the review ended and the writing of this report began at 10:21:54 UTC (all times from `date -u`). I did
not write any of the code.

- I ran no `lean`, `lake`, Python or other build tool or script, and downloaded nothing.
- I sent no statement, file content or file name to any external service or web search.
- I changed, moved or deleted no existing file.
- I took Lean's acceptance of the proofs and the recorded compiler output as given.
- I read the contract as data only.
- **Shell use.** Besides `cat`, `sed -n`, `grep`, `sha256sum`, `date -u`, `ls`, `wc` and `cmp`, I used `diff` (root
  module and axiom check against the v4c release), `awk` (line lengths, one column listing), `cut`, `sort`, `head`,
  `tail`, `find` (`-name`, `-newermt`) and shell `for`/`while`/`if` loops, all read-only. I also read files with the
  Read tool.
- **Disclosure: files created.** This report is the only file I created. The session's checkpointing rule asks for a
  progress file under the agent's configuration folder. The request allows exactly one file, so I did not create one.
- **Context read.** `AUDIT_4B.md` (format model) and its response, which says that the version 5 modules were
  released as version 4 of the record. That release is version 4 of the record (Zenodo 10.5281/zenodo.25561102). Its `lean/` tree was the
  base of the `cmp`, and I also read its `BUILD_ORDER.txt` and the counts in its `VERIFICATION.md`.
- **Request detail.** `AxiomsCheck/SGCritAxioms.lean` has 38 lines, 34 of them `#print axioms` lines, as the request says.

## Files

I took the checksums at the start (contract 10:12:11, Lean files 10:16:20, build records 10:16-10:20) and again at
10:21:47 UTC. None changed. `find -newermt` shows that no file under the Lean tree was modified after the review
started. The latest edits are:
- `SGCrit.lean` (10:11:32.32) and `AxiomsCheck/SGCritAxioms.lean` (10:11:32.36);
- `Contract.lean` (10:08:27) and `SpecC.lean` (10:02:10).

| file | sha256 | use |
|---|---|---|
| `SGCrit/SpecC.lean` (new) | `d25640a5bc26db3295976badd64ce72b28a4c62ed7487cc429c7aed3d105949a` | read in full |
| `SGCrit/Contract.lean` (new) | `4e19c38b669c84b94a2857fc12a15e8b7bc20eb3c1a760b1ba9df8fee868d40f` | read in full |
| `SGCrit.lean` (changed) | `681eed86465633683945f376ccbb4678c2a18821277b295ab47bbb3506121729` | read in full; `diff` with v4c |
| `AxiomsCheck/SGCritAxioms.lean` (changed) | `f003dd6c6bed89d27bbfe6bbb18b3c313eb4b98494028bb27b96ab4397b7511b` | read in full; `diff` with v4c |
| `SGCrit/Spec.lean` | `8afebd3c340c5df6f4e3bda7fb66440d2914005bc6c6111280345d5d9b5c821a` | read in full |
| `SGCrit/Spec4.lean` | `135a5190535ae37c0240e2437fa63aa8d045c84548a5dbf11ef7224c6f8ef1ee` | `BorsukGraphBound`, `stmt_schrijver` |
| `SGCrit/FromBU.lean` | `7a46684213039f0bb2a131584d203fe144cc891120b851b14e2a98bd9c2579f7` | header, `schrijver_BU`, `sg_colorable` (lines 1-80) |
| `SGCrit/Spec5.lean` | `63d9b3d4c82f9ed9b795a94806fdb7e4691bbe180c31d55ad0cc4594535a8aaa` | imported by SpecC; `cmp`, greps |
| the other 30 modules | as recorded in the result list of the clean rebuild (all match) | `cmp` with v4c, greps |
| `lakefile.toml` | `ff95dab9ba60dcfad1a263599a4efac3c0843c873a8d57f5156a9c959e383ce4` | `cmp` with v4c |
| `lean-toolchain` | `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c` | `cmp` with v4c |
| the contract | `33d5b75754b82ab0f982ad319cb3f450365bad8247f2f5443a8a0453c5e4369f` | **matches the request**; read in full, Lemma C' (lines 23-81) closely |
| the result list of the first development build | `fe63045bf62cbe45f4856ed11cb24fbaa33b6ca226ab073fdafdd99696fd5aae` | read, with `.out` and `.time` files |
| the result list of the second development build | `7d4a69a75ef8a78fac6132bb627725857fcf03c6f7a7ae3884c878e29b34e8ee` | read, with `.out` and `.time` files |
| the result list of the clean rebuild | `0260d9eadb0be9d348aed944a4ca9e5feada4a1b12e698e37a362b1ee13cbee6` | read; all 38 `.out` (37 empty), all exit statuses, three command lines, the pushed sources, their checksum list |
| the axiom output of the clean rebuild | `99a44e04a41f4b772fcd31c535a0709b5e9a453fafd2cb0d3e3b2235e167dc91` | read (34 lines) |
| `AUDIT_4B.md` | `a6b920c724f2fe35508c627564fe53f78c31cc26b850ba9651c24cf20e907907` | format model |

## Method

1. **Contract.** I read the whole file. I read the Lemma C' section closely:
   - the statement (the contract:25-30) and the definition of "critical" (:14);
   - the edge claim (:34-35), the map `φ` (:37-45) and the homomorphism (:47);
   - the uniqueness (:49-62) and the pull-back (:64-65).
2. **Statements.** I compared `SpecC.lean` clause by clause with the contract and with the statement that the author
   confirmed. I computed `relab` and `pre` by hand for small cases (`n = 5, 7`, every `x` at the wrap).
3. **Proofs.** I read `Contract.lean` as a mathematical argument and redid every case split of the relabelling
   lemmas. I read the signatures of `sg_colorable`, `schrijver_BU`, `stmt_schrijver`, `BorsukGraphBound`,
   `premise_LS` and `IsCriticalEdge`.
4. **Unchanged files.** `cmp` shows that 34 modules, `lakefile.toml` and `lean-toolchain` are byte-identical to the
   frozen v4c release. The root module adds `import SGCrit.Contract` and one two-line paragraph (SGCrit.lean:33-34).
   The axiom check adds three lines (:36-38), for 34 in all.
5. **Greps.**
   - Forbidden tokens and `set_option` in all 38 Lean files.
   - Meta-programming, attributes, `variable` and attribution text in the new files.
   - Wording rules and internal folder, file and build names in all Lean files.
6. **Build provenance.** I matched the sha of every current file against the build records (section D).

## Answers to the questions

### A. Statement faithfulness

**The relabelling `relab x i = (i + x + 2) mod n` (SpecC.lean:21-23).** It is a cyclic-order-preserving bijection
`Fin (n−2) → [n] ∖ {x, x+1}`, and it makes `x − 1` and `x + 2` consecutive.
- **Values.** `i + x + 2 ≤ (n−3) + (n−1) + 2 = 2n − 2`, so the value is `i + x + 2` or `i + x + 2 − n`
  (`relab_val'`, Contract.lean:33-38).
- **It misses `x` and `x+1`.**
  - `x` would need `i + 2 = 0` or `i = n − 2`.
  - `x + 1` would need `i = n − 1`, or `i + 1 = 0` when `x = n − 1`.
  - These are `relab_ne_x` and `relab_ne_x1` (:40-54).
- **Bijection.** It is injective (:56-64) and onto the other `n − 2` points (`relab_surj`, :70-84).
  - The preimage of `y` is `y − x − 2` if `y ≥ x + 2`, and `y + n − x − 2` otherwise.
  - I checked the boundary cases `x = n − 2` (`x + 2 ≡ 0`, preimage `y`) and `x = n − 1` (`x + 1 ≡ 0`, preimage
    `y − 1` with `y ≥ 1`).
- **Order.**
  - For `i + 1 < n − 2`, `relab x (i+1) = cycSucc (relab x i)` (:86-96).
  - The wrap `n − 3 → 0` of `C_{n−2}` goes to `x − 1 → x + 2`: `relab x 0 = x + 2` (:98-108) and
    `cycSucc (relab x (n−3)) = x` (:110-118).
  - So the edges of `C_{n−2}` are exactly the consecutive pairs of `[n] ∖ {x, x+1}` in the induced order, with the
    one new pair `{x−1, x+2}`. This is the contract's `C_{n−2}` (:27), with the orientation preserved.
- **Hand check, `n = 7`.** Positions `0..4` go to `2..6` for `x = 0`, to `0..4` for `x = 5`, and to `1..5` for
  `x = 6`.
- **The rotation.** It puts `x + 2` at `0`, as the docstring says (SpecC.lean:9). The confirmed statement allows any
  rotation, and edges, colourability and criticality do not depend on it.

**`pre`, `V'` and `W'` (SpecC.lean:25-27, :34).** `pre x S` is the preimage of `S` under `relab x`.
- `relab` misses `x` and `x+1`. Also `x + 1 ∉ V` and `x ∉ W`, by disjointness.
- So `pre x V` is `V ∖ {x}` read in `C_{n−2}`, and `pre x W` is `W ∖ {x+1}` read in `C_{n−2}`. These are the
  contract's `V'` and `W'` (:28).

**Conclusion (0) (:33-34).** It is faithful.
- `V' W' : SGVert (n−2) (k−1)` with `V'.1 = pre x V.1`, `W'.1 = pre x W.1` and `(SG (n−2) (k−1)).Adj V' W'`.
- The vertex type carries `|V'| = k − 1` and stability in `C_{n−2}`. Adjacency means distinct and disjoint.
- So this is "`V'W'` is an edge of `SG(n−2,k−1)`".

**Conclusion (1) (:33, :35).** It is captured.
- Stability and size come from the codomain type of `φ` (`SGVert (n−2) (k−1)`). Edge preservation comes from `→g`.
- `∀ i ∈ (φ A).1, relab x i ∈ A.1` is `relab(φ(A)) ⊆ A`, which is "`φ(A) ⊆ A`" under the contract's
  identification.
- So `φ(A)` is `A` minus exactly one element: `relab(φ(A)) ⊆ A ∖ {x, x+1}` has `k − 1` elements. That element is
  `x` or `x + 1` when `A` contains one of them.
- In particular `φ(V) = V'` and `φ(W) = W'` are forced, since `V ∖ {x}` and `W ∖ {x+1}` have exactly `k − 1`
  elements. So `VW` does map onto `V'W'`, and clause (2) is not vacuous.

**Clause (2) (:36).** It is faithful.
- `s(φ A, φ B) = s(V', W')` is the unordered equality `{φ(A), φ(B)} = {V', W'}`, and `s(A, B) = s(V, W)` is
  `{A, B} = {V, W}`.
- The hypothesis `(SG n k).Adj A B` restricts it to edges.
- So this is "only `VW` maps onto `V'W'`".

**Clause (3) (:37-38): stronger than asked, and true.** It holds for every `m`.
- **Why it holds.** The contract's pull-back (:64-65) never uses the number of colours: `c' ∘ φ` is proper on
  `SG(n,k) − VW` because `φ` maps every edge other than `VW` to an edge other than `V'W'`.
- **The confirmed form.** `m = n − 2k + 1 = (n−2) − 2(k−1) + 1` is the confirmed clause (3).
- **`m = 0`.** The case is vacuous, because `SG(n−2,k−1) − V'W'` has vertices.
- **No named input** is involved.

**The criticality forms (:42-46, :49-54).** Both are faithful.
- **`stmt_lemmaC_critical`.** It is `premise_LS n k → … → IsCriticalEdge (SG (n−2) (k−1)) s(V', W') →
  IsCriticalEdge (SG n k) s(V, W)`. `V'` and `W'` are fixed by their underlying sets.
- **Lean's notion of critical.** `IsCriticalEdge G e` is `χ(G − e) < χ(G)` (Spec.lean:46-47). The contract's
  "critical" is `χ(SG − VW) = d + 1` (:14). Under `premise_LS n k` the two notions agree on both sides.
  - **For `SG(n,k)`.** `premise_LS` gives `χ ≥ d + 2` and `sg_colorable` gives `χ ≤ d + 2`. Deleting one edge lowers
    `χ` by at most one, so `χ(SG − VW) < χ(SG)` holds exactly when `χ(SG − VW) = d + 1`.
  - **For `SG(n−2,k−1)`.** `premise_LS n k` implies `premise_LS (n−2) (k−1)`, because a `(d+1)`-colouring of
    `SG(n−2,k−1)` composed with `φ` would colour `SG(n,k)`. So `χ(SG(n−2,k−1)) = d + 2` too.
  - So the Lean hypothesis "`V'W'` critical" is equivalent to the contract's, not stronger.
- **What is assumed.** Only the lower bound for `SG(n,k)` is a named input. The upper bound for `SG(n−2,k−1)` is
  `sg_colorable`, which is proved with no named input.
- **`stmt_lemmaC_BU`.** It is the same with `BorsukGraphBound`. `schrijver_BU` needs `1 ≤ k` and `2k ≤ n`, and both
  hold.

**The hypotheses (:31-32).** Nothing is missing and nothing is added.
- **The list.** `2 ≤ k`, `2k + 1 ≤ n` (the contract's `d ≥ 1`), `Adj V W`, `x ∈ V`, `cycSucc x ∈ W` and
  `cycSucc (cycSucc x) ∈ V`. This is exactly the contract's list (:25-26) and the confirmed one.
- **`k ≥ 2` is needed.** For `k = 1`, `V' = W' = ∅`, and `SG(n−2, 0)` has no edge.
- **`n ≥ 2k + 1` is not a finding.**
  - As far as I can see, the proof does not need it. Every use, through `omega`, also holds for `n = 2k`, where
    `SG(2k,k)` is a single edge.
  - It is the contract's hypothesis, so keeping it is faithful.
- **The mirror configuration.** `x, x+2 ∈ W` and `x+1 ∈ V` is the same statement with `V` and `W` swapped. The edge
  and `s(V, W)` are symmetric.
- **Truncation.** No natural subtraction truncates: `n − 2 ≥ 3` and `k − 1 ≥ 1`.
- **Not vacuous.** Take `n = 5`, `k = 2`, `x = 0`, `V = {0,2}`, `W = {1,3}`. Then `relab 0` sends `0, 1, 2` to
  `2, 3, 4`, `V' = {0}` and `W' = {1}`, which is an edge of `SG(3,1) = K_3`.

**`φ` is existential.** The statement says "there is a homomorphism `φ`" with (1)-(3), and does not fix rules
(i)-(iv). The contract's `φ` and the author's simplification of rule (iv) are proof devices, and no choice made in
Lean can affect the statement (section B, finding 2).

### B. Soundness and hygiene

**Greps.**
- **Forbidden tokens.** None of `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, `unsafe`, `implemented_by`,
  `extern`, `partial`, `decreasing_by`, `ofReduceBool` or `trustCompiler` occurs in the 38 Lean files
  (case-insensitive). The only hits are the `#print axioms` lines and the comment "Axiom check" (SGCritAxioms.lean:3).
- **`set_option`.** The only ones are the five `maxHeartbeats 1000000` of the unchanged SixC.lean and SixD.lean.
- **The new files.**
  - They have no `macro`, `elab`, `syntax`, `notation`, `instance`, `attribute` or `@[…]`.
  - Contract.lean has `variable {n k : ℕ}` (:17), as do Arc, Arc6, Five and others, and `open Classical in` before
    `delC` (:186). Both are harmless.
  - There is no licence, URL or attribution text, and no line over 120 characters in the four new or changed files.
- **Axioms.** All 34 axiom lines of the clean rebuild are exactly `[propext, Classical.choice, Quot.sound]`. This
  includes `lemmaC`, `lemmaC_critical` and `lemmaC_BU`.

**The arithmetic (Contract.lean:21-118).** It is correct. I redid every case of each `split_ifs`.
- `mod_cases` (:21-24): from `s < 2m`, `s % m` is `s` or `s − m`.
- `cycSucc_val'` (:26-31) and `relab_val'` (:33-38), the latter with `s = i + x + 2 < 2n`.
- `relab_ne_x`, `relab_ne_x1`, `relab_injective` and `relab_surj`: the cases are as in section A.
- `relab_cycSucc` (:86-96): both sides are `(i + x + 3) mod n`.
- The wrap lemmas:
  - `relab_cycSucc_last` (:98-108): for `i = n − 3`, `cycSucc i = 0` and `relab x 0 = (x + 2) mod n`.
  - `cycSucc_relab_last` (:110-118): `relab x (n−3) = (x + n − 1) mod n`, whose successor is `x`.

**Sets in `C_{n−2}` (:122-182).** They are correct.
- `mem_pre` and `pre_disjoint`.
- `pre_eq_of_avoid`: two sets avoiding `x` and `x+1` with equal `pre` are equal (by `relab_surj`).
- `pre_erase_of`: erasing `x` or `x + 1` does not change `pre`.
- `card_pre`: the image of `pre x S` under the injective `relab x` is `S`.
- `pre_cycIndep`: its wrap hypothesis says that if `y ∈ S` with `y + 1 = x`, then `x + 2 ∉ S`. This is exactly the
  contract's "the only new adjacency is `{x−1, x+2}`" (:34).

**`delC` and rules (i)-(iv) (:186-193).**
- **Rules (i)-(iii)** are exactly the contract's (:38-40): `x` if `x ∈ A`; else `x + 1` if `x + 1 ∈ A`; else
  `x + 2` if `x + 2 ∈ A`.
- **Rule (iv).** `delC` takes the least label of `A ∩ W` when it is nonempty; this is `A ∩ W'`, since `x + 1 ∉ A`
  here. Otherwise it takes the least label of `A`. The final `else x` is unreachable for `k ≥ 1` (`delC_mem`,
  :218-229).
  - When `A ∩ W' = ∅`, this is the simplification the author allowed.
  - When `A ∩ W' ≠ ∅`, it also differs from the contract, which deletes the first element of `A ∩ W'` after `x + 2`
    in cyclic order. Example, 0-based: `n = 11`, `k = 3`, `x = 3`, `V = {3,5,10}`, `W = {1,4,8}`, `A = {1,6,8}`. The
    contract deletes `8`, and Lean deletes `1`.
- **Why this is harmless.** The proof uses only that some element of `W'` is deleted (`delC_W`, :209-216), which is
  the author's own remark. The statement is existential in `φ`. The module docstring describes the Lean rule
  correctly, but it does not say that the rule departs from the contract in this case (finding 2).

**`φ(A)` is a stable `(k−1)`-subset (:231-257).** This is correct.
- **`erase_avoid`.** `A ∖ {delC A}` avoids `x` and `x + 1`.
  - If `x ∈ A`, then `x` is deleted, and `x + 1 ∉ A` by stability.
  - If `x + 1 ∈ A`, then `x + 1` is deleted.
- **`erase_wrap`.** `x − 1` and `x + 2` are not both in `A ∖ {delC A}`:
  - in (i), `x − 1 ∉ A`;
  - in (ii), `x + 2 ∉ A`;
  - in (iii), `x + 2` is deleted;
  - otherwise, `x + 2 ∉ A`.

  These are the contract's cases (:44).
- **The size** is `k − 1`, by `card_pre` and `card_erase_of_mem`.

**The homomorphism (:263-279).** It is correct.
- Disjointness passes to subsets and to `pre`.
- `φ(A) ≠ φ(B)` because `φ(A)` has `k − 1 ≥ 1` elements and is disjoint from `φ(B)`. This is the contract's
  "`φ(A) ≠ ∅` because `k ≥ 2`" (:47).

**Uniqueness: `keyV` and `keyW` (:309-350).** Both follow the contract's argument (:51-62) step by step.
- **`keyV`.** From `φ(A) = V'` it gets `A ∖ {delC A} = V ∖ {x}`.
  - If `x ∈ A`, then `A = V`.
  - If `x + 1 ∈ A`, this contradicts stability, since `x + 2 ∈ V ∖ {x} ⊆ A`.
  - Otherwise `x + 2 ∈ A`, so rule (iii) deletes it, which contradicts `x + 2 ∈ V ∖ {x}`.
  - It uses `x + 2 ≠ x` (`hx2x`, :302-307, from `n ≥ 3`).
- **`keyW`.** `B` is disjoint from `V`, so `x ∉ B` and `x + 2 ∉ B`.
  - If `x + 1 ∈ B`, then `B = W`.
  - Otherwise `W ∖ {x+1}` has `k − 1 ≥ 1` elements, all in `B`, so `B` meets `W`. Rule (iv) then deletes an element
    of `W` other than `x + 1`, which lies in `W' = B ∖ {delC B}`. Contradiction.
- **The main proof (:351-364).** It treats both orientations of `Sym2`. The disjointness of `V` and `B` comes from
  the adjacency once `A = V`.

**Colouring transfer (:365-383).** It is correct. `A ↦ C(φ A)` is proper because `φ` maps an edge `AB ≠ VW` to an
edge other than `V'W'`, by the same two-orientation argument. It works for every `m`.

**The chromatic-number glue in `lemmaC_critical` (:386-412).** It is correct. The chain is:
1. `χ(SG − VW) ≤ χ(SG' − V'W')`, by `chromaticNumber_le_of_forall_imp` with clause (3);
2. `< χ(SG')`, the hypothesis;
3. `≤ d + 2`, by `sg_colorable (n−2) (k−1)` with `(n−2) − 2(k−1) + 2 = n − 2k + 2`;
4. `≤ χ(SG)`, by `premise_LS n k` through `ENat.add_one_le_iff`.

`lemmaC_BU` (:415-418) supplies `premise_LS n k` by `schrijver_BU`, with `1 ≤ k` and `2k ≤ n`.

**Dead code.** `hx2W` (Contract.lean:290) is never used (finding 4). `W'` gets its stability from `W` itself through
`erase_wrap`.

**Copying.** Nothing looks copied.
- The names are project-specific, and the proofs are short and in the style of the earlier modules.
- Mathlib is used only through named lemmas: `Nat.mod_eq_sub_mod`, `Finset.card_image_of_injective`,
  `Finset.insert_erase`, `Finset.min'_mem`, `SimpleGraph.Coloring.mk`, `SimpleGraph.deleteEdges_adj`,
  `SimpleGraph.chromaticNumber_le_of_forall_imp`, `ENat.add_one_le_iff`, `Sym2.eq_iff`, and others.

### C. Docstring wording

- **Named inputs.** The phrases match the statements:
  - "with no named input" (SpecC.lean:12, :29; Contract.lean:283);
  - "relative to the named input `premise_LS n k`" (SpecC.lean:15, :40; Contract.lean:385);
  - "with the Borsuk graph bound as the only named input" or "as its only named input" (SpecC.lean:16, :48;
    Contract.lean:414).
- **Forbidden phrases.** None of "unconditional", "premise-free" (or "premise free") or "named premise" occurs in any
  of the 38 Lean files.
- **Internal names.** No internal folder or file name occurs in any Lean file. I grepped for the folder, box and
  build-round names of the record, for the contract's file name, `.md` and "audit".
- **The source of Lemma C'.** SpecC.lean:6-7 and SGCrit.lean:33 cite "the [internal draft] of [that / the] work on
  critical edges, version 3" (finding 1).
- **The other docstrings are accurate.** This covers `relab` (SpecC.lean:9, :21), `pre` (:10, :25) and the three
  statements. The module docstring of Contract.lean (:9-11) describes the Lean `φ` correctly.

### D. Build provenance

| current file (sha prefix) | development rounds | clean rebuild |
|---|---|---|
| `SpecC` (`d25640a5`) | the first development build: rc 0, no output | rc 0, no output |
| `Contract` (`4e19c38b`) | the second development build: rc 0, no output. Earlier version `0965a446`: the first development build rc 1 | rc 0, no output |
| `SGCrit.lean` (`681eed86`), `AxiomsCheck` (`f003dd6c`) | not compiled in a development round | rc 0; 34 axiom lines, all standard |
| the 34 unchanged modules | — | rc 0, no output |

- **The request is accurate.**
  - The only failure in the development rounds was the earlier `Contract.lean` in the first development build. It had unsolved
    goals in `card_pre`, an unknown identifier from an unused `split_ifs` name in `delC_mem`, and a failed rewrite
    in `keyW`. The current version supersedes it.
- **The clean rebuild.**
  - It ran 10:11:35-10:14:53 UTC, three seconds after the last edit.
  - It used Lean v4.35.0 with `-DautoImplicit=false -DrelaxedAutoImplicit=false` and the object directory
    a fresh object directory.
  - It compiled 38 files, every one with rc 0 (every `.time` file says "Exit status: 0"). 37 `.out` files are empty,
    and the axiom output has 34 standard lines.
  - All 38 shas in its `RESULTS.txt` match the current files. The pushed sources are `cmp`-identical to the tree (38/38;
    `lakefile.toml` and `lean-toolchain` are not copied there, and the build does not use `lake`). The push manifest
    lists the 38 Lean files, with the current shas for the four new or changed ones.
- **Waves.** From the start times there are 23 waves, as in the v4c release, with two additions:
  - `SpecC` joins wave 6 (with `Special`), and `Contract` joins wave 21 (with `Example124`).
  - This order respects the new imports: `SpecC ← Spec5` (wave 5), and `Contract ← SpecC, FromBU` (wave 20).

## Findings

**1. SHOULD-FIX. SpecC.lean:6-7 and SGCrit.lean:33: the source of Lemma C' is given as "the [internal draft] of the
work on critical edges, version 3".**
- *Problem.*
  - The contract is an internal working document. A reader of the Lean record cannot obtain it, and
    the phrase is internal process vocabulary, like the folder names that the docstrings avoid.
  - "The work on critical edges of Schrijver graphs, … version 3" reads as the note formalised by the rest of the
    library:
    - the note is about critical edges of Schrijver graphs;
    - the root docstring calls the note "version 3" a few lines earlier (SGCrit.lean:21).
  - But Lemma C' is not in the note. It comes from a separate follow-up work, and the contract cites the note's
    Theorems 1.1-1.3 as earlier results (the contract:140, :164-165). A reader will look for Lemma C' in the
    note and not find it.
  - This affects neither the statements nor the proofs.
- *Fix.* Docstrings only. SpecC, Contract (which imports SpecC), SGCrit and the axiom check must then be compiled
  again.
  - SpecC.lean:6-7: "A contraction lemma for critical edges of Schrijver graphs ("Lemma C'"). It is not part of the
    note formalised by the other modules; it comes from a separate follow-up work (cite that work by its public title
    once it has one). Let `k ≥ 2`, …"
  - SGCrit.lean:33: "The contraction lemma ("Lemma C'" of a separate follow-up work on critical edges, not of the
    note) is stated in `SGCrit.SpecC` and proved in …"
  - Keep the contract's version and sha (`33d5b757…`) in the README or the audit record, not in a docstring. If a
    README goes with the release, its section on Lemma C' should say the same.

**2. NIT. Contract.lean:9-11 (`delC`, :188-193): rule (iv) also departs from the contract when `A` meets `W'`, and the
docstring does not say so.**
- *Problem.* The simplification the author confirmed covers the case `A ∩ W' = ∅`.
  - When `A ∩ W' ≠ ∅`, Lean deletes the least label of `A ∩ W`, while the contract deletes the first element of
    `A ∩ W'` after `x + 2` in cyclic order.
  - Example, 0-based: `n = 11`, `k = 3`, `x = 3`, `V = {3,5,10}`, `W = {1,4,8}`, `A = {1,6,8}`. The contract deletes
    `8`, and Lean deletes `1`.
  - This is harmless. The proof uses only that some element of `W'` is deleted (`delC_W`), which is the author's own
    remark. `stmt_lemmaC` is existential in `φ`, so no statement depends on the choice, and the author need not
    confirm it.
  - But a reader comparing with the contract is not told that this `φ` differs from the contract's in both cases of
    rule (iv). The docstring says only "which one does not matter".
- *Fix.* Append to Contract.lean:11: "This differs from rule (iv) of Lemma C', which deletes the first element of
  `A ∩ W'` after `x + 2` in cyclic order (or, if there is none, the first element of `A` after `x + 2`); `stmt_lemmaC`
  asserts only that some such `φ` exists." Do this only if Contract.lean is compiled again anyway (for example, with
  finding 1).

**3. NIT (process). If these modules are released, the build record must come from the final clean rebuild.**
- *Problem.* the first development build failed on an earlier `Contract.lean`, and the development rounds never compiled the root
  module or the axiom check. Only the clean rebuild supports "38 files, no errors, no warnings, 34 standard axiom lines".
  If finding 1 is applied, a new clean rebuild replaces it.
- *Fix.*
  - Package the final clean rebuild's 38 `.out` files and its `RESULTS.txt`. For the current tree these are
    the clean rebuild, with `RESULTS.txt` `0260d9ea…` and axiom output `99a44e04…`.
  - In `BUILD_ORDER.txt`, wave 6 becomes `SGCrit/Special.lean SGCrit/SpecC.lean` and wave 21 becomes
    `SGCrit/Example124.lean SGCrit/Contract.lean`; the other waves stay as they are.
  - `VERIFICATION.md`: 38 Lean files, 38/38 exit code 0, 34/34 axiom lines and 38/38 shas.
  - README: add a section on Lemma C' with the statements, the named inputs, the source (finding 1) and the remark of
    finding 2. Add `lemmaC`, `lemmaC_critical` and `lemmaC_BU` to the axiom list.

**4. NIT (cosmetic). Contract.lean:290: `hx2W` is never used.**
- *Problem.* `have hx2W : cycSucc (cycSucc x) ∉ W.1` is dead code. The contract's "`x+2 ∉ W`" (:35) is not needed in
  Lean, because `W'` gets its stability from `W` itself (`x + 1 ∈ W`) through `erase_wrap`. The linter did not flag
  it: the `.out` files are empty.
- *Fix.* Delete the line if Contract.lean is compiled again anyway.

## Verdict

**SOUND WITH FIXES.**

- **Statements.**
  - `relab` is the cyclic-order-preserving bijection `Fin (n−2) → [n] ∖ {x, x+1}` that makes `x − 1` and `x + 2`
    consecutive. `pre x V` and `pre x W` are the contract's `V'` and `W'`.
  - `stmt_lemmaC` states (0)-(3) of the confirmed statement:
    - `V'W'` is an edge of `SG(n−2,k−1)`;
    - there is a homomorphism `φ` with `φ(A) ⊆ A` (read through `relab`), which forces `φ(V) = V'` and
      `φ(W) = W'`;
    - `VW` is the only edge mapped onto `V'W'` (both orientations of `Sym2`);
    - colourings transfer for every `m`, which is stronger than the confirmed form and still true, with no named
      input.
  - `stmt_lemmaC_critical` is the contract's criticality transfer, relative to the named input `premise_LS n k`.
    Under that input, Lean's `IsCriticalEdge` agrees with the contract's "`χ = d + 1`" on both graphs.
    `stmt_lemmaC_BU` has the single named input `BorsukGraphBound`.
  - The hypotheses are exactly the contract's. Nothing is missing, nothing is added, and nothing is vacuous.
- **Proofs.**
  - The relabelling arithmetic is right in every case, including both wraps.
  - Rules (i)-(iii) of `delC` are the contract's, and rule (iv) satisfies the only property the proof uses.
  - `φ(A)` is a stable `(k−1)`-set, and `φ` is a homomorphism.
  - `keyV` and `keyW` are the contract's uniqueness argument, and the chromatic-number glue is correct.
  - There is no `sorry`, `admit`, `axiom`, `native_decide` or new `set_option`, and the axioms are the standard three.
  - Nothing looks copied.
  - The clean rebuild compiled exactly the current 38 files, with no output other than the 34 axiom
    lines.
- **Fixes.** Counts by class: **BLOCKING 0, SHOULD-FIX 1, NIT 3.**
  - None concerns the soundness or the faithfulness of the Lean statements.
  - Finding 1 (the docstrings' citation of an internal document, which is easily read as the note) should be fixed
    before release. It changes docstrings only, but those files must be compiled again.
  - The others are documentation, process and cosmetic nits.
