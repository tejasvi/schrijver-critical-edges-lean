# AUDIT_5C: delta audit of the Lean proofs of Theorem 1.4 (d = 5, 6, 7) of *Critical edges of Schrijver graphs* (version 4)

Date: 2026-12-23 (UTC). Reviewer: fresh and independent, working read-only.

## 0. Header

### Method

- **Order of reading.**
  1. The request.
  2. AUDIT_5B.md and AUDIT_5B_RESPONSE.md.
  3. The note: Theorem 1.4 (`thm:seven`, main.tex l. 75-79), Section 7 (l. 272-325) and Section 8 (l. 327-351).
- **d = 7.**
  - I read every line of D7Thm.lean, Thm14All.lean and CovChunks.lean.
  - In the data modules I read the imports, the docstrings, the shape of each definition, and every theorem statement and proof. This covers V4, V5, V6, Cov4, Cov5 and Cov6, the coverage parts Cov4a, Cov4b, Cov4i, Cov5a, Cov5e, Cov6a and Cov6q, and the certificate files C4aa, C4al, C5a and C6a. I did not read the numbers.
  - For all other parts I checked mechanically that they equal the files I read up to the part letter (normalised SHA-256, see 1.1).
  - From unchanged modules I re-read the signatures that D7Thm uses (RotMask, Thresh, CorL, SmallReg, RotEdge, Spec, Main).
- **Fixes.**
  - The record keeps the pre-fix files in an archive of the files as the first review read them.
  - Their SHA-256 prefixes are exactly those in the checksum table of AUDIT_5B. So I diffed every changed file against the version that the first audit read.
- **Provenance of the colourings** (question 3).
  - I read the scripts that transported and lifted colourings (not part of this release) without running them.
  - I read the relevant part of the working log of the record.
  - I counted the colourings in the ancillary JSON files with grep. I did not recompute any colouring.
- **Hygiene.** I grepped all 180 .lean files, and checked that every module is reachable from the root by following import lines in a shell loop.
- **Tools.** cat, sed -n, grep, ls, wc, sha256sum (also `-c`), cmp, diff, cut, awk, find, sort, comm, date -u, and the Read tool.
  - I did not build, run or download anything, and I ran no Lean, Python or script.
  - Nothing was sent to an external service.
- **Taken as given, from the request.**
  - A clean rebuild of the frozen tree (180 Lean files) from an empty object directory compiled every file with exit code 0 and no messages.
  - The compiled sources are byte-identical to the current tree.
  - AxiomsCheck/SGCritAxioms.lean printed 47 lines, each exactly `[propext, Classical.choice, Quot.sound]`.
  - The data theorems are checked by `decide +kernel`.

### Tree state

- **Locations.**
  - Lean root: the Lean tree (`lean/` in this release).
  - The note: the `main.tex` of version 4 of the note.
- **Contents.** 182 files: lakefile.toml, lean-toolchain and 180 .lean files:
  - the root SGCrit.lean and AxiomsCheck/SGCritAxioms.lean;
  - 52 files in SGCrit/;
  - 12 in SGCrit/D5/, 24 in SGCrit/D6/ and 90 in SGCrit/D7/.
- **Frozen tree.** The frozen-tree checksum list (180 lines) names exactly the 180 .lean files of the tree. `sha256sum -c` against it passed at 18:19, 18:21 and 18:39 UTC. So the tree I read is the frozen tree.
- **Changes since the checksum table of AUDIT_5B.**
  - *Changed:* SGCrit.lean, AxiomsCheck/SGCritAxioms.lean, SpecD, SpecC, Contract, Spec4, Spec5, Cert and Thm14.
  - *New:* Thm14All.lean and the 90 files of SGCrit/D7/.
  - *Removed:* AxiomsCheck/AxD5.lean (now an archive) and the six Probe files (now an archive).
  - *Unchanged* (same prefix): lakefile, toolchain, Mask, Gen, Cover, RotEdge, RotMask, CorL, SmallReg, Thresh, D5Thm, D6Thm, CovChunks, Spec, Spec2, Spec3, Basic, Arc, Main, FromBU, and all of D5 and D6.
  - D7Thm.lean is byte-identical to the draft that the first audit read.
- **Certificate files.** C4aa-C4bq, C5a-f and C6a-d are byte-identical to an earlier emission kept in an archive of that emission. Only V4-V6 and the Cov files were re-emitted, with a different split, as the working log says.

### Checksums (SHA-256, first 16 hex digits)

| File | SHA-256 prefix |
|---|---|
| main.tex (the note, version 4) | 208af824da8b70f1 |
| audits/AUDIT_5B.md | 0e0c34f9261818f5 |
| audits/AUDIT_5B_RESPONSE.md | 21f186bd84d24c8a |
| frozen-tree checksum list | 8bc2536fbf9e39a5 |
| the working log of the record (read) | ddef7a8564afc22d |
| the transport script, the dihedral transport script, the lifting script (read, not run) | c050bb116cf735d8, 086a194152558890, 8e68f518ff4e1b50 |
| SGCrit.lean | c3980d722fdd2fcb |
| lakefile.toml | ff95dab9ba60dcfa |
| lean-toolchain (v4.35.0) | ca5f1f601d34c490 |
| AxiomsCheck/SGCritAxioms.lean | 49b61852ea7196fc |
| SGCrit/SpecD.lean | 20458e5045f75b26 |
| SGCrit/SpecC.lean | 9d249a242f61d488 |
| SGCrit/Contract.lean (diff; docstrings; `delC`) | 58eef82fe4ee0c04 |
| SGCrit/Spec4.lean | 8ba018a17339dfa0 |
| SGCrit/Spec5.lean | 24a18e47351422bc |
| SGCrit/Cert.lean | 529520edc5a8cf2b |
| SGCrit/Thm14.lean | 681436f606332988 |
| SGCrit/Thm14All.lean | 1d9016782350eb03 |
| SGCrit/D7Thm.lean | 08f2f181a799ddce |
| SGCrit/CovChunks.lean | 10945a1cd955a6a1 |
| SGCrit/RotMask.lean, Thresh.lean (definitions and signatures used) | fbf21e21ea76836d, d8a2321d07b9bcac |
| SGCrit/CorL.lean, SmallReg.lean, RotEdge.lean (statements used) | 8626b0393ad70c4d, 58c11389b83328be, 1b091919b722b2ed |
| SGCrit/Spec.lean, Main.lean (`stmt_colouring`, `IsRegular`, `colouring`) | 8afebd3c340c5df6, bd858153d03c6ae8 |
| SGCrit/D5Thm.lean, D6Thm.lean (docstrings, statements) | ee3b1c2da205f824, 27e81f3a869bfb03 |
| SGCrit/Example124.lean, SixC.lean, SixD.lean (grep only) | d73d26488ad89968, 80ab747a974e6ec7, 269c4172979b6b5f |
| SGCrit/D7, all 90 files concatenated in C-locale name order | d99e5dc7eab7d25d |
| D7/V4, V5, V6 | 5365df1d911009fb, 944cd2dc64d79663, 37f6fa8aedf8be83 |
| D7/Cov4, Cov5, Cov6 | 66a3d46c71572ee6, c935060b491fd040, b8431c725da40be4 |
| D7/Cov4a, Cov4b, Cov4i | 233692e9b0884e06, 0caeee49eddeee3a, 43df1a38bfb8e408 |
| D7/Cov5a, Cov5e, Cov6a, Cov6q | 470cd859d5516486, 0391cafa79880124, 34477346cd9d7757, 41ffa7d972857d28 |
| D7/C4aa, C4al, C5a, C6a | b23d7dee777afa02, 2bdcf38e7d1a86ee, d186551e32209a50, 5da273f34e68b7c9 |
| SGCrit/D5 (12 files) and SGCrit/D6 (24 files), concatenated | 534a7a57b7d82937, de7223fe2da5e4b6 (as in AUDIT_5B) |
| Pre-fix copies in the archive of the files as the first review read them: SGCrit.lean, SGCritAxioms, SpecD, SpecC, Contract, Spec4, Spec5, Cert, Thm14 | 9403312e9df36c77, f003dd6c6bed89d2, 22d45393be3abd26, eb26c0f7a6446e99, 07b3405290eed80f, 135a5190535ae37c, 63d9b3d4c82f9ed9, 055a5b0ce951e017, dd60f0f8634d2508 (all as in AUDIT_5B) |
| an archive (the removed AxD5) | 108ba7ec88d0fe4f (as in AUDIT_5B) |

## Summary

**Verdict: SOUND WITH FIXES.** BLOCKING 0, SHOULD-FIX 2, NIT 9.

- **d = 7.**
  - The case analysis is correct and complete:
    - k = 4: every interlacing edge, by certificates up to rotation;
    - k = 5 and 6: the small edges, by certificates up to rotation;
    - k = 7: Theorem 1.1, via `isRegular_of_noThree_eq`;
    - k ≥ 8: no small edges, by `three_mul_le_of_not_hasThree`.
  - The chunked coverage proofs establish coverage over the full vertex lists. The theorems used are stated for the full lists.
  - The certificate counts equal the numbers of rotation classes: 429, 23 and 4. They also agree with the note's shape counts.
  - `thm14_BU_567` is exactly the first sentence of Theorem 1.4 for d = 5, 6, 7, relative to the named input `BorsukGraphBound`. `thm14_colouring_567` is its colouring part, with no named input.
- **The fixes.**
  - Every item of the response is applied as it states. The edits to SpecC, Contract, Spec4, Spec5 and SpecD touch docstrings only, and no existing statement or proof changed.
  - Some leftovers remain:
    - the root still says "the note is unchanged, version 3" (S2);
    - three "Section 7" references are stale (N2);
    - "colouring form" remains outside SpecD (N1);
    - the root heading still has the old title (N3).
  - The response does not mention that AxD5.lean was removed (N5).
- **Documentation.** The conventions are respected throughout. One factual inaccuracy: the provenance sentence in SpecD.lean:26-27 attributes all six special d = 6 colourings to the note's ancillary files. Per the record's own scripts and log, one of them was pulled back by the map of Lemma 7.1 from a colouring that the record's own search found (S1).
- **Hygiene.**
  - None of `sorry`, `admit`, `axiom`, `native_decide` or meta-programming occurs, and all imports are plain.
  - The only exception to the request's list is five pre-existing `set_option maxHeartbeats` lines in SixC/SixD, which are unchanged since the released record v4c and do not affect soundness (N6).

## 1. d = 7 (question 1)

### 1.1 Data modules: statements

**Vertex lists** (V4.lean:36-41, V5.lean:24-29, V6.lean:60-65).
- Each `VLk` is *defined* as the concatenation of its parts:
  - VL4 = VL4a ++ ... ++ VL4i (9 parts);
  - VL5 = VL5a ++ ... ++ VL5e (5 parts);
  - VL6 = VL6a ++ ... ++ VL6q (17 parts).
- `VLk_eq : VLk = cycSets n k` is proved by `decide +kernel`, with (n, k) = (15, 4), (17, 5), (19, 6), that is, n = 2k + 7.
- `VLk_complete : VertsComplete n k VLk` follows by rewriting with `VLk_eq` and applying the generic `vertsComplete_cycSets` (3 ≤ n by `norm_num`). The first audit found that lemma correct, and Gen is unchanged.
- **Sizes.**
  - Every part is a pure numeric literal.
  - The totals are 450, 1122 and 2508, the vertex counts of SG(15,4), SG(17,5) and SG(19,6).
  - Part a holds exactly the vertices that avoid position 0 (330, 792 and 1716 even masks). The other parts hold exactly those that contain 0 (8 × 15, 82 + 83 + 82 + 83, and 8 × 49 + 8 × 50 odd masks).
  - None of this is needed for soundness, since `VLk_eq` pins the list. It confirms the split described in the working log.

**Certificates** (C4aa.lean:8-20 and the like).
- **Statement.** Each file defines one `List Cert` literal and proves `C??_ok : certsOK VLk 8 C?? = true` by `decide +kernel`:
  - VL4 for the C4 files, VL5 for C5 and VL6 for C6;
  - 8 = d + 1 colours.
- **All files have this statement.** I removed the certificate lines and replaced each file's own name and part letter. After that:
  - all 43 C4 files have one SHA-256 (b7e2106199e54303);
  - the 6 C5 files have another (44092ed26590b904);
  - the 4 C6 files have a third (d27a537a8f65d138).
- **Literals.** All 456 certificate lines have the form `(V, W, [8 anchors], [colours])` with numerals only, and the largest colour is 7.
- **Counts.**
  - k = 4: 429 (42 files of 10, plus C4al with 9);
  - k = 5: 23 (4, 3, 3, 4, 4, 5);
  - k = 6: 4 (one per file).

**Coverage parts** (Cov4a.lean:49, Cov5a.lean:12, Cov6a.lean:10). Each part is proved by `decide +kernel`.

| Part lemma | n | first ends | second ends | small | reg | keys |
|---|---|---|---|---|---|---|
| `cov4x` | 15 | `VL4x` | `VL4` | false | false | `certKeys (C4aa ++ ... ++ C4bq)` |
| `cov5x` | 17 | `VL5x` | `VL5` | true | false | `certKeys (C5a ++ ... ++ C5f)` |
| `cov6x` | 19 | `VL6x` | `VL6` | true | false | `certKeys (C6a ++ ... ++ C6d)` |

After replacing the part letter, each family of parts has one SHA-256:

| Family | Parts | SHA-256 prefix |
|---|---|---|
| Cov4 | 9 | 8620ae451a1c126d |
| Cov5 | 5 | e46a5315401c66b4 |
| Cov6 | 17 | 68e7d15ce7b6d512 |

So every part has the statement I read: the second argument is the full list, and the keys are those of the full certificate list.

**Assembly** (Cov4.lean:59-68, Cov5.lean:18-27, Cov6.lean:28-37).
- **Certificate lists.**
  - `C4 := C4aa ++ ... ++ C4bq` (43 lists).
  - `C4_ok : certsOK VL4 8 C4 = true` is proved by 42 rewrites with `certsOK_append` and the 43 part lemmas. `certsOK_append` is at Thresh.lean:37-39 and is proved by `simp`.
  - C5 (6 lists, 5 rewrites) and C6 (4 lists, 3 rewrites) are built the same way.
- **Coverage theorems.**
  - `cov4 : covAllR 15 VL4 VL4 false false (certKeys C4) = true`;
  - `cov5 : covAllR 17 VL5 VL5 true false (certKeys C5) = true`;
  - `cov6 : covAllR 19 VL6 VL6 true false (certKeys C6) = true`.
- These are exactly the hypotheses `hcov` and `hcs` of `colorable_of_covAllR_rot` (RotMask.lean:132-135), with As = Bs = VL the complete vertex list.

### 1.2 Does the split cover the whole vertex list?

**Yes.**

- **The statement is about the full list.** The theorem that D7Thm uses, `cov4`, is stated for the full `VL4`; the split exists only inside its proof. The kernel checks that proof, so a split that missed part of VL4 could not produce this statement.
- **The proof is also transparent:**
  1. `show` replaces `VL4` and `C4` by their defining concatenations. Both are defined by exactly these terms (V4.lean:36, Cov4.lean:59), so this is delta unfolding and involves no computation.
  2. `covAllR_append` (CovChunks.lean:12-14) says `covAllR n (A ++ B) Bs .. = (covAllR n A Bs .. && covAllR n B Bs ..)`.
     - It holds because `covAllR` is `As.all ..` (RotMask.lean:64-67); it is proved by `simp [covAllR, List.all_append]`.
     - Eight rewrites split the 9-part list completely. With one rewrite fewer, some `rw [cov4x]` would find no instance.
  3. Each conjunct is rewritten to `true` by its part lemma, whose second list and key list are the full ones. Then `rfl` closes `true && ... && true = true`.
- Cov5 (4 rewrites, 5 parts) and Cov6 (16 rewrites, 17 parts) work the same way.

### 1.3 The case analysis in D7Thm

| Range | Proof (D7Thm.lean) | Check |
|---|---|---|
| k = 4 (base, n = 15) | `d7_base`, l. 19-25: `colorable_of_covAllR_rot VL4_complete cov4 C4_ok` | `small = reg = false`, so both side hypotheses `false = true → ..` are closed by `cases`. This covers every interlacing edge in either orientation: V is rotated to contain 0, and keys are matched up to rotation and up to exchanging V and W. |
| k = 5, 6 (n = 17, 19) | `d7_small`, l. 33-40: `colorable_of_covAllR_rot` with VL5/cov5/C5_ok, resp. VL6/cov6/C6_ok | `small = true`, and its side hypothesis is supplied by `h3 : ¬ HasThree V.1 W.1`; `reg = false`. |
| k = 7 (n = 21) | l. 41-43: `isRegular_of_noThree_eq` and `colouring` | n = 3·7 and 1 ≤ 7 are closed by `omega`, so V is regular (SmallReg.lean:28-29). Theorem 1.1 (`colouring`, Main.lean:23; `stmt_colouring`, Spec.lean:51-53) gives `Colorable (n - 2*7 + 1)`, which is rewritten to `7 + 1`. |
| k ≥ 8 | l. 30-32 | `three_mul_le_of_not_hasThree` (CorL.lean:141-142) gives 3k ≤ n = 2k + 7, hence k ≤ 7. With 4 < k, `interval_cases` leaves k = 5, 6, 7, and there are exactly three branches. At k ≥ 8 no edge satisfies ¬HasThree, and `corL` handles these levels by contraction. |

**The theorems built on these cases:**
- `d7_colouring` (l. 46-48) is `corL 7 4` with d ≥ 1 and K ≥ 2 by `norm_num`, `n := 2k + 7` and `rfl`. Its type `Colorable 8` agrees with `Colorable (7 + 1)` up to numeral reduction.
- `thm14_colouring_7` (l. 51-52): from 7/2 = 3 < k, `omega` gives 4 ≤ k.
- `thm14_BU_7` (l. 55) applies `thm14_BU_of_colouring` (Thm14.lean:26-46, unchanged and checked by the first audit).

**The case analysis is correct and complete.** It is the scheme of Section 8 for d = 7:
- K = ⌊7/2⌋ + 1 = 4;
- small shapes exist only for k ≤ d = 7;
- at k = 7 the only small shape, (2,1)^7, has a regular end.

### 1.4 Thm14All and `thm14_BU_567`

- **What Thm14All states** (l. 14-19). Both theorems are built from the six per-d theorems:
  - `thm14_colouring_567 : stmt_thm14_colouring 5 ∧ stmt_thm14_colouring 6 ∧ stmt_thm14_colouring 7`;
  - `thm14_BU_567 : stmt_thm14_BU 5 ∧ stmt_thm14_BU 6 ∧ stmt_thm14_BU 7`.
- **The statement is unchanged.** The definition of `stmt_thm14_BU d` (SpecD.lean:60-62) did not change; only docstrings did (section 2). The first audit found that it states exactly the first sentence of Theorem 1.4 for one d, with `BorsukGraphBound` as the only named input. In ℕ, `d / 2 < k` is k > ⌊d/2⌋.
- **Conclusion: yes.** `thm14_BU_567` is the formalized part of Theorem 1.4 for d = 5, 6, 7: its first sentence, relative to the named input. `thm14_colouring_567` is the colouring part, with no named input.
- **Not formalized.** The second sentence is not formalized, and the documentation says so (SpecD.lean:29-31, SGCrit.lean:44-45).

### 1.5 Cross-check of the counts

The kernel enforces coverage, so these counts are not needed for soundness. They confirm that the data are what the docstrings say and that no certificate is redundant.

| Level (d = 7) | Edges checked | Certificates | Expected |
|---|---|---|---|
| k = 4, n = 15 | all interlacing edges, up to rotation and exchange of V and W | 429 | **Rotation classes:** C(15,7)/15 = 429 classes of complements D; no 7-subset of Z_15 is fixed by a non-trivial rotation. **Ordered edges with 0 ∈ V:** 8 · 429 = 3432 = C(14,7). **Dihedral classes:** (6435 + 15 · 35)/30 = 232, the note's 232 shapes. |
| k = 5, n = 17 | small edges, up to rotation | 23 | **Small shapes:** 3 with m = 5, 9 with m = 6, 4 with m = 7, 16 in all, matching the note's 16 colourings at (7, 5). **Rotation classes:** 3 + 15 + 5 = 23. |
| k = 6, n = 19 | small edges, up to rotation | 4 | 1 shape with m = 6 and 3 with m = 7, all reflection-symmetric: 4, matching the note's 4 colourings at (7, 6). |
| k = 7, n = 21 | small edges | 0 (Theorem 1.1) | One shape, (2,1)^7, with a regular end, as in the note. |

## 2. The fixes (question 2)

**What the diffs against the pre-fix copies show.**
- **Contract.lean:** only l. 5 and 11-12 (module docstring) and l. 286 (docstring of `lemmaC`) changed. This is docstrings only, as required.
- **SpecC.lean:** l. 4, 6 and 28. **Spec4.lean:** l. 5. **Spec5.lean:** l. 4 and 10. All are docstrings.
- **SpecD.lean:** the module docstring and the docstrings of `AllCompSmall` and `stmt_thm14_colouring` changed. The three definitions (l. 38-62) did not.
- **Cert.lean:** the module docstring changed and the unused `Decidable` instance was removed.
- **Thm14.lean:** the module docstring changed and `allCompSmall_iff` was added. `cor73`, `thm14_BU_of_colouring`, `thm14_colouring_5` and `thm14_BU_5` are unchanged.
- **SGCrit.lean:** one import and the docstring.
- **SGCritAxioms.lean:** 13 lines appended.

| Response item | Where now | Applied as stated? |
|---|---|---|
| 1. S1, d = 7 | D7Thm, Thm14All, SGCrit/D7/*; SpecD.lean:21-22; SGCrit.lean:38-45 | **Yes.** d = 7 is proved (section 1). SpecD and the root say that the first sentence is formalized for d = 5, 6, 7 and the second sentence is not. The response's description of the d = 7 data (ancillary colourings moved by rotations and reflections) agrees with the generation scripts and log. |
| 2. S2, build and axioms | SGCrit.lean:9; SGCritAxioms.lean:39-51 | **Yes.** The root has `import SGCrit.Thm14All`, and all 180 modules are reachable from the root, so `lake build` builds everything. There are 13 new `#print axioms` lines with exactly the names listed, 47 in all, matching the 47 printed lines. The record claim holds (given), and the current tree equals the frozen-tree list. **Not mentioned:** AxD5.lean was removed (N5). |
| 3. S3, version text | SpecC.lean:4, 6, 28; Contract.lean:5, 11-12, 286; Spec4.lean:5; Spec5.lean:4, 10; SGCrit.lean:31, 34-45 | **Yes, as far as it goes.** "Lemma C'" and "not in version 3" are gone from the whole tree (grep). Rule (iv) is described as in version 4 (and `delC`, Contract.lean:191-196, as stated). The version map and the version-4 paragraph are in the root. Spec4 and Spec5 say "which accompanied version 3 of the note", and Section 9 appears in Spec5 and the root. **Leftovers:** "the note is unchanged, version 3" at SGCrit.lean:22 (S2); "Section 7" at Spec5.lean:87 and Example124.lean:5, 44 (N2); the old title as the root heading (N3). |
| 4. N1-N3 | SpecD.lean:11-12, 36-37, 16-18, 52-53 | **Yes, in SpecD.** "Colouring form" for Theorem 1.4 remains elsewhere (N1). |
| 5. N4 | Thm14.lean:5, 10-11 | **Yes.** |
| 6. N5 | Cert.lean:6-11 | **Yes.** The instance is gone and the description matches `VertsComplete` and `certOK`. |
| 7. N6 | (the Probe files) | **Yes.** No `Probe*` file is in the tree (`find -iname '*probe*'`); they are in an archive outside the tree. |
| 8. N7 | SpecD.lean:22-27 | **Yes,** but the provenance sentence is inaccurate for one colouring (S1). |
| 9. N8 | Thm14All.lean:14-19 | **Yes.** The reason given for keeping `d5_critical_iff` is right: Thm14 imports D5Thm, so D5Thm comes before `thm14_BU_of_colouring`. |
| 10. N9 | Thm14.lean:17-18 | **Yes.** The proof term `⟨fun h ⟨x, hx⟩ => h x hx, fun h x hx => h ⟨x, hx⟩⟩` is correct, since `AllCompSmall` and `HasThree` (RotEdge.lean:17-19) have the same body. The lemma sits next to `cor73`. |

**Is the response accurate?**
- Everything it states is accurate, including "no statement and no proof changed" for the existing declarations; the additions are the ones it lists.
- It is silent on two points:
  - the removal of AxD5.lean (N5);
  - the S3 and N3 leftovers listed above (S2, N1, N2, N3).
- The response file (17:23 UTC) predates the clean build (17:28-18:01 UTC per the working log), so its build-record sentence was a forecast when it was written. It is now true (given; the tree equals the frozen list).

## 3. Documentation (question 3)

**Conventions.**
- "Named input" and "with no named input" are used consistently in the new and changed docstrings.
- None of "unconditional", "premise-free" or "named premise" occurs anywhere in the tree (grep).
- No docstring contains an internal path, project name, record file name or tool name. I grepped for internal path fragments, file names and tool names.

**New docstrings: accurate.**
- **D7Thm module** (l. 7-15): the thresholds, the levels, "up to rotation", the k = 7 regular end and "for k ≥ 8 there are none" all match the code.
- **D7 data modules:**
  - "with `0 ∈ V`" and "up to rotation" are correct;
  - "all components of size at most two" is `small = true`;
  - "checked in the kernel" is correct.
- **CovChunks and Thm14All:** accurate.
- **Wording points:** see N1 and N9.

**Changed docstrings.**
- **SpecD:** accurate except the provenance sentence (S1) and N7. Its N7 sentence on the Lean route is accurate:
  - at k = K, every interlacing edge with 0 ∈ V is checked for d = 5, and one per rotation class for d = 6, 7;
  - Corollary 7.2 is used only inside `corL`;
  - Corollary 7.4 is not formalized.
- **Root:** accurate except S2, N3 and N4.
- **SpecC and Contract:** accurate.
- **Spec4 and Spec5:** accurate except N8.
- **Cert:** accurate.
- **Thm14:** accurate except N1.

**The provenance sentence** (SpecD.lean:26-27).
- **What it says:** "The colourings for `d = 7`, and six for `d = 6`, were obtained from the colourings in the note's ancillary files by rotations and reflections of the cycle or by the map of Lemma 7.1; all are checked in the kernel."
- **d = 7: correct, as far as the working records show.**
  - **k = 4:** from the ancillary files `anc/contraction/certs/colourings_audit_d7/res_k4.json` (92 entries with a colouring) and `pull_k4.json` (140, obtained there by the map of Lemma 7.1). 92 + 140 = 232, the number of shapes at (7, 4). The record log says "112" for res_k4; the file has 92.
  - **k = 5 and 6:** from `res_k5.json` (16) and `res_k6.json` (4).
  - **Method:** the transport script moves each colouring to a rotation key by a map x ↦ ±x + r and verifies it on every edge. The transport applied only rotations and reflections here.
- **"All are checked in the kernel": correct.** Every certificate list is in a `decide +kernel` theorem, and all of them enter `C4_ok`/`C5_ok`/`C6_ok` (and the D6 analogues).
- **d = 6: the count "six" is right, but one of the six does not come from the ancillary colourings.** The working log says:
  - five colourings at k = 4 were transported from `colourings_d6.json` by dihedral maps (the dihedral transport script);
  - one, of shape (1,2,1,3,1;1,1,1,2,1), was "lifted along phi of Lemma 7.1 from my colouring of SG(12,3) - V'W'" (the lifting script). That script imports its colouring routine from the record's own generator ("our own generator module (search only)").
  - So for that colouring, the colouring that was pulled back is the record's own, not the note's (S1). This does not affect soundness.

## 4. Hygiene (question 4)

**Forbidden constructs and meta-programming.** None of the following occurs in any of the 180 files:
- `sorry`, `admit`, `axiom` (as a declaration), `native_decide`, `decide +native`, `ofReduceBool`;
- `implemented_by`, `extern`, `unsafe`, `opaque`, `partial`;
- `macro`, `macro_rules`, `elab`, `syntax`, `notation`, `run_cmd`, `#eval`;
- `open Lean`, `MetaM`, `TacticM`, attributes (`@[`), `local`, `scoped`.

Other findings of the grep:
- `#print` occurs only in AxiomsCheck (47 lines).
- The two `instance`s are the `LeftCommutative` instances that the first audit checked (Mask.lean:19, Gen.lean:17).

**`set_option`.** Five lines `set_option maxHeartbeats 1000000 in` (SixC.lean:76; SixD.lean:22, 186, 277, 371).
- They are pre-existing: both files are byte-identical to the copies in the released record v4c.
- No file added or changed since uses `set_option`.
- They do not affect soundness: they raise an elaboration time limit and do not touch the kernel check. They do not fit the request's literal criterion (N6).

**Imports.**
- Every import is a plain `import X` line at the top of its file.
- The 11 non-project imports are Mathlib modules:
  - Algebra.BigOperators.Group.Finset.Piecewise;
  - Algebra.Order.BigOperators.Group.Finset;
  - Algebra.Polynomial.Roots;
  - Analysis.InnerProductSpace.PiL2;
  - Combinatorics.SimpleGraph.Coloring.Vertex;
  - Combinatorics.SimpleGraph.DeleteEdges;
  - Data.Nat.Bitwise;
  - Order.Interval.Finset.Fin;
  - Order.SuccPred.ENat;
  - Topology.Algebra.Polynomial;
  - Topology.Order.IntermediateValue.
- Every module is reachable from the root.

**Finite checks.** All finite checks of the D7 modules are `decide +kernel` (87 in total):
- 53 certificate lemmas;
- 31 coverage parts;
- 3 vertex-list identities.

## Findings

### BLOCKING

None.

### SHOULD-FIX

**S1. SGCrit/SpecD.lean:26-27 — the provenance sentence is inaccurate for one d = 6 colouring.**

*Problem.*
- The sentence says that the colourings for d = 7 and six for d = 6 "were obtained from the colourings in the note's ancillary files by rotations and reflections of the cycle or by the map of Lemma 7.1".
- By the working records (the working log; the lifting script), one of the six d = 6 colourings, at shape (1,2,1,3,1;1,1,1,2,1) with k = 4, was obtained differently. It is the pull-back along φ of Lemma 7.1 of a colouring of SG(12,3) − V′W′ that the record's own search found, not one from the ancillary files.
- For d = 7 the transport applied only rotations and reflections. The map of Lemma 7.1 enters only through the ancillary `pull_k4` colourings, which were obtained in the ancillary files.
- This does not affect soundness, since every certificate is checked in the kernel. But it is a factual claim in the statement module, and the request asked about it.

*Fix.* Say exactly what was done, for example: "The colourings for `d = 7`, and five for `d = 6`, were obtained from colourings in the note's ancillary files (some of them obtained there by the map of Lemma 7.1) by rotations and reflections of the cycle; one more for `d = 6` was obtained by the map of Lemma 7.1 from a colouring of `SG(12,3) - V'W'` found by a separate search, like the remaining colourings; all are checked in the kernel." Adjust the last clause if some other colourings have another source.

**S2. SGCrit.lean:22-23 — stale version text left over from AUDIT_5B S3.**

*Problem.*
- The root still says "The statements of version 4 of this Lean record (the note is unchanged, version 3: the named inputs from the Borsuk graph bound ...) are in `SGCrit.Spec4`".
- This is the "version 3 described as current" text that S3 of the first audit cited (its SGCrit.lean:21). It was corrected in Spec4.lean:5 and Spec5.lean:4, but not here.
- It now contradicts l. 34-37 of the same docstring (record version 5 accompanies version 4 of the note).

*Fix.* Use the Spec4 wording, for example: "The statements added in version 4 of this Lean record (which accompanied version 3 of the note), the named inputs from the Borsuk graph bound of [ST20, Section 4.1], are in `SGCrit.Spec4`; ...".

### NIT

**N1. "Colouring form" for Theorem 1.4.**
- *Where:* Thm14.lean:7-8 and 48; D5Thm.lean:47; D6Thm.lean:40, 45; D7Thm.lean:45, 50.
- *Problem:*
  - N3 of AUDIT_5B asked for "colouring part (the 'if' direction)". This was applied only in SpecD and Thm14All.
  - D7Thm.lean:45 and :50 (likewise D6Thm.lean:40 and :45) give `d7_colouring` and `thm14_colouring_7` the same docstring. The first theorem has the explicit threshold k ≥ 4 and 8 colours.
- *Fix:* "Theorem 1.4, `d = 7`, colouring part (the "if" direction), for `k ≥ 4` (with no named input)", and similarly elsewhere.

**N2. Stale "Section 7".**
- *Where:* Spec5.lean:87; Example124.lean:5 and 44.
- *Problem:* these place the example in SG(12,4) in "Section 7" without naming a version. In version 4, Section 7 is the contraction lemma, and the example is in Section 9 (as Spec5.lean:10 and SGCrit.lean:31 now say).
- *Fix:* "Section 9 of version 4 of the note (Section 7 of version 3)".

**N3. The root heading has the old title.**
- *Where:* SGCrit.lean:12.
- *Problem:* the heading is the title of versions 1-3 of the note ("Edges at regular vertices of Schrijver graphs are critical"). The version map (l. 34-37) gives the version-4 title but does not say that the title changed. S3 of the first audit asked for the map "including the change of title".
- *Fix:* add "(titled *Edges at regular vertices of Schrijver graphs are critical* in versions 1–3)" to the map, or retitle the heading.

**N4. "Their finite checks are colourings".**
- *Where:* SGCrit.lean:43-44.
- *Problem:* the finite checks also include the vertex-list identities `VLk = cycSets n k` and the coverage checks `covAll`/`covAllR`.
- *Fix:* "Their finite checks (vertex lists, colouring certificates and coverage of all interlacing edges) are checked in the kernel".

**N5. AxD5.lean was removed without mention, and `d5_critical_iff` is no longer axiom-checked.**
- *Where:* AxiomsCheck/; D5Thm.lean:54.
- *Problem:*
  - The response does not mention the removal.
  - Most of AxD5's lines are subsumed by the new lines, because `#print axioms` reports transitive dependencies: `d5_colouring`, the D5 data lemmas and the generic lemmas.
  - `SGCrit.d5_critical_iff` is a public theorem with the named input `BorsukGraphBound`. It is no longer in any axiom check. By the hygiene scan it can only use the standard three axioms.
- *Fix:* add `#print axioms SGCrit.d5_critical_iff` (48 lines), or state the removal in the build record.

**N6. `set_option maxHeartbeats`.**
- *Where:* SixC.lean:76; SixD.lean:22, 186, 277, 371.
- *Problem:*
  - These lines do not fit the request's hygiene criterion ("no `set_option` in all files").
  - They are pre-existing (byte-identical in the released record v4c) and do not affect soundness.
- *Fix:* either state the exception in the release's verification text (maxHeartbeats only, in two Theorem 1.3 modules from record version 3), or remove the lines by splitting those proofs.

**N7. `thm14_colouring_567` is not mentioned.**
- *Where:* SpecD.lean:21-22.
- *Problem:* the sentence "`thm14_BU_567` collects the three" omits `thm14_colouring_567`.
- *Fix:* "`thm14_colouring_567` and `thm14_BU_567` collect the three".

**N8. Bare "version 3" in Spec5.**
- *Where:* Spec5.lean:7-8.
- *Problem:*
  - "version 3 has the case of at most two colours" and "version 3 has it after the rotation" mean record version 3 (Spec3).
  - The header of the same docstring now says that the record version accompanied "version 3 of the note". So a reader may take these as statements about the note's version 3, which states Lemma 6.1 in general.
  - Spec4.lean:8, 22, 27, 67 and 90 ("versions 1–3", "versions 2 and 3") have the same ambiguity, but "of this record" at l. 15 and 47 makes it clearer.
- *Fix:* "record version 3" (optional in Spec4).

**N9. Cosmetic.**
- *Long lines:* lines over 120 characters in changed docstrings: SGCrit.lean:31, SpecC.lean:6, Contract.lean:12, Spec5.lean:10 and Cert.lean:8.
- *Heading split:* the heading at Spec4.lean:5-6 is split over two lines that both start with `#`, so it renders as two headings (pre-existing).
- *Docstrings:* the two theorems of Thm14All have no docstrings of their own.
- *Unused lemma:* `covAll_append` (CovChunks.lean:16-18) is unused.
- *Fix:* re-wrap the long lines and join the heading; the docstrings are optional; keep or drop the lemma.

## Verdict

**SOUND WITH FIXES.**

- `thm14_colouring_567` (with no named input) and `thm14_BU_567` (with `BorsukGraphBound` as the only named input) prove the first sentence of Theorem 1.4 for d = 5, 6, 7.
- **d = 7.** The case analysis is correct and complete, and the chunked coverage proofs cover the full vertex lists. The statements those proofs establish are about the full lists, and every finite check is `decide +kernel`.
- **The response.** Its items are applied as it states, the docstring-only edits touch docstrings only, and the tree is the frozen tree.
- **No BLOCKING issue.** Before release:
  - correct the provenance sentence in SpecD (S1);
  - remove the remaining "the note is unchanged, version 3" from the root docstring (S2).
- The NITs are documentation wording, one axiom-check line and the pre-existing `set_option` lines.
