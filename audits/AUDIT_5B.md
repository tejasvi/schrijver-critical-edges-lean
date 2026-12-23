# AUDIT_5B: Lean proofs of Theorem 1.4 (d = 5, 6) of *Critical edges of Schrijver graphs* (version 4)

Date: 2026-12-23 (UTC). Reviewer: fresh and independent, working read-only.

## 0. Header

### Method

- I read the request first. Then I read Theorem 1.4 of the note (`thm:seven`, main.tex l. 75-77), Section 7 (l. 272-325: Lemma 7.1, Corollaries 7.2-7.4) and Section 8 (l. 327-350). I checked the theorem numbering in the preamble: all environments share one counter per section. So Theorem 1.4 = `thm:seven`, Lemma 7.1 = `lem:contract`, Corollary 7.2 = `cor:mono`, 7.3 = `cor:level` and 7.4 = `cor:reform`.
- I read every line of the new modules that are not data: SpecD, Mask, Cert, Gen, Cover, RotEdge, RotMask, CorL, SmallReg, Thresh, Thm14, D5Thm and D6Thm. I also read CovChunks, the draft D7Thm (its structure only), the root module, the lakefile, the toolchain file and both axiom-check files.
- From earlier modules I read the definitions and statements that the new code uses, and checked that they are used as stated. These are: Spec, Spec2, Spec4 and SpecC; `cycPred`, `rot` and `rotSet` in Basic; `fwd_eq`, `rotV`, `rotV_adj`, `colorable_of_rot` and `Interlacing.rotSet` in Arc; `colouring` in Main; `schrijver_BU` and `ST20_BU` in FromBU; and the statement of `lemmaC` with the `relab`/`pre` helpers in Contract.
- For the data modules (SGCrit/D5/\*, SGCrit/D6/\*) I read the imports, the shape of each definition, every theorem statement and the number of certificates in each file. I did not read the numbers themselves.
- Tools used: `cat`, `sed -n`, `grep`, `ls`, `wc`, `sha256sum`, `date -u`. I did not build, run or download anything.
- Taken as given from the build record, as stated in the task:
  - every module in scope compiles with Lean v4.35.0 and the pinned Mathlib (rev 56a00585...) with no errors and no warnings;
  - the data theorems are checked by `decide +kernel`;
  - `#print axioms` for `d5_colouring`, `d5_critical_iff`, `corL`, `interlacing_pre`, `colorable_of_certOK`, `colorable_of_covAll_rot` and `vertsComplete_cycSets` gives at most `propext`, `Classical.choice` and `Quot.sound`. The data lemmas give `propext` only;
  - the d = 6 modules compile the same way;
  - Lemma 7.1 and the earlier library results were audited before.

### Tree state

- I took the checksums at 17:06 UTC and found them unchanged at 17:11 UTC.
- The most recent modification times of in-scope files are:
  - SGCrit/D6/C4\*.lean, Cov4.lean and V4.lean: 16:55 UTC;
  - CovChunks.lean and D7Thm.lean: 16:57 UTC.
- The directory SGCrit/D7/ did not exist at 16:59 UTC. Files appeared in it at about 17:05 UTC, during this audit. They are out of scope and I did not read them.

### Checksums (SHA-256, first 16 hex digits)

The Lean root is the Lean tree (`lean/` in this release). The note is the `main.tex` of version 4 of the note.

| File | SHA-256 prefix |
|---|---|
| main.tex (the note, version 4) | 208af824da8b70f1 (agrees with the request) |
| the request | 82ea9f9bf29ac5dc |
| SGCrit.lean | 9403312e9df36c77 |
| lakefile.toml | ff95dab9ba60dcfa |
| lean-toolchain (v4.35.0) | ca5f1f601d34c490 |
| AxiomsCheck/AxD5.lean | 108ba7ec88d0fe4f |
| AxiomsCheck/SGCritAxioms.lean | f003dd6c6bed89d2 |
| SGCrit/SpecD.lean | 22d45393be3abd26 |
| SGCrit/Mask.lean | 9fb8916a55322044 |
| SGCrit/Cert.lean | 055a5b0ce951e017 |
| SGCrit/Gen.lean | bc0b49cc87c41a57 |
| SGCrit/Cover.lean | 8a7ef3a46cad3ffe |
| SGCrit/RotEdge.lean | 1b091919b722b2ed |
| SGCrit/RotMask.lean | fbf21e21ea76836d |
| SGCrit/CorL.lean | 8626b0393ad70c4d |
| SGCrit/SmallReg.lean | 58c11389b83328be |
| SGCrit/Thresh.lean | d8a2321d07b9bcac |
| SGCrit/Thm14.lean | dd60f0f8634d2508 |
| SGCrit/D5Thm.lean | ee3b1c2da205f824 |
| SGCrit/D6Thm.lean | 27e81f3a869bfb03 |
| SGCrit/D7Thm.lean (draft, structure only) | 08f2f181a799ddce |
| SGCrit/CovChunks.lean | 10945a1cd955a6a1 |
| SGCrit/Spec.lean | 8afebd3c340c5df6 |
| SGCrit/Spec2.lean | dde249f8c566d788 |
| SGCrit/Spec3.lean (grep only) | 811c21fae2c3d129 |
| SGCrit/Spec4.lean | 135a5190535ae37c |
| SGCrit/Spec5.lean (grep only) | 63d9b3d4c82f9ed9 |
| SGCrit/SpecC.lean | eb26c0f7a6446e99 |
| SGCrit/Basic.lean | c0faea480b33914a |
| SGCrit/Arc.lean (parts used) | 8cb4b083c2c4b500 |
| SGCrit/Main.lean (statement of `colouring`) | bd858153d03c6ae8 |
| SGCrit/FromBU.lean (statements used) | 7a46684213039f0b |
| SGCrit/Contract.lean (statement of `lemmaC`, helpers) | 07b3405290eed80f |
| SGCrit/Probe3, Probe35, ProbeP2a, ProbeP2b, ProbeP2c, ProbeP2d (.lean) | 8aeea7b014231396, 187c3e8209ba5698, 13a1b27837c60c6e, 4f0a6f2ce5a03dfb, f91185d644a27125, d8b5b3ea20b3a421 |

**Data modules.** For these I read the statements and counted the certificates.

- **SGCrit/D5.** All 12 files concatenated in name order: 534a7a57b7d82937.
  - Certificates: C3a 6f1f4af8712f5a5e, C3b 26f1edb3f51088f5, C3c 15a4883b4ab6fd49, C3d f3a6c722744a7bc9, C3e 1ced73e43c862ef7, C3f ae72d74dcafc4c2c, C4a 69285c42e5fb0fb9, C4b 07a67b0e462650ca.
  - Coverage and vertex lists: Cov e3d36302ba27fd53, V3 19c4b3493d4c6adf, V4 1c82150b702ed005, V5 e03c7ae434970d7c.
- **SGCrit/D6.** All 24 files concatenated in name order: de7223fe2da5e4b6.
  - Certificates for k = 4: C4a 9d8086a7325335ba, C4b c4db7a462fb8a426, C4c e8b67392248e6890, C4d e9b4efc63e44543d, C4e 4f233eba615a19ce, C4f 7e51deb40dacaf75, C4g 7122813ed862b153, C4h 94a415ca5c34dc10, C4i 5a85dc8feb67c85e, C4j c076a79556d79aba, C4k 4133f70e230bbcbc, C4l 15b92f2105f803ed, C4m 520f336d43887f0e, C4n 91d4b5cac79f0768, C4o 0bd267b590a9547d, C4p 60b9015281fb7bfd.
  - Certificates for k = 5: C5a e408c8e7a79531df, C5b 74febe63def0336a, C5c 20343a6fb975f00c, C5d 939ad8bcf3e5833c.
  - Coverage and vertex lists: Cov4 b7c5a2a7fbe48bd7, Cov5 3b88e536a3d6b4da, V4 3f077693a0a9f862, V5 64d8a18d2188d6e3.

## Summary

**Verdict: SOUND WITH FIXES.** BLOCKING 0, SHOULD-FIX 3, NIT 9.

**What is proved.**
- The statements are faithful for d = 5 and d = 6.
- I found no gap in the reduction to kernel checks:
  - the certificate checker is sound;
  - the vertex generator is proved complete;
  - the three mask tests are used in the correct direction;
  - the coverage checks reach every interlacing edge (in either orientation, after a rotation);
  - the level induction `corL` is a correct form of Corollary 7.3;
  - the transfer to criticality uses the library's Schrijver bound and [ST20, Theorem 20], both derived from `BorsukGraphBound`.

**What needs fixing.**
- Documentation:
  - d = 7 is not formalized, and the documentation does not say so (S1);
  - the root module and the Lemma 7.1 files still describe version 3 (S3).
- Build record: the Theorem 1.4 modules are not reached by the default build and have no axiom check (S2).

## A. Statements

**A.1 `stmt_thm14_colouring d`** (SpecD.lean:44-46). The statement is: `∀ k, d / 2 < k → ∀ V W : SGVert (2k+d) k, Adj V W → Interlacing V.1 W.1 → (SG(2k+d,k) - s(V,W)).Colorable (d + 1)`.

- In ℕ, `d / 2` is ⌊d/2⌋, so `d / 2 < k` is exactly "k > ⌊d/2⌋".
- The definitions used are the ones accepted in earlier audits:
  - `SGVert`/`SG` (Spec.lean:32-39): independent k-subsets of C_n, adjacent when distinct and disjoint;
  - `Interlacing` (Spec2.lean:38-40): the [ST20] form. For two disjoint k-sets it says exactly that they alternate along C_n, which is the note's definition. The new code uses it only in the direction Interlacing ⇒ alternation (`altOK_of_interlacing`), which is proved.
- The statement has no named input. It is the colouring content of the "if" direction. Together with χ(SG(2k+d,k)) = d + 2 it is equivalent to "interlacing ⇒ critical".
- It does not express "only if". That direction has no colouring form and appears only in A.2. On the docstring wording, see N3.

**A.2 `stmt_thm14_BU d`** (SpecD.lean:50-52). The statement is: `BorsukGraphBound → ∀ k, d / 2 < k → ∀ V W, Adj V W → (IsCriticalEdge (SG(2k+d,k)) s(V,W) ↔ Interlacing V.1 W.1)`.

- `IsCriticalEdge` (Spec.lean:46-47) is χ(G - e) < χ(G).
- `BorsukGraphBound` (Spec4.lean:51-52) is the only hypothesis, so it is the only named input.
- For one fixed d, this is exactly the first sentence of Theorem 1.4.

The proved instances are:
- d = 5: `thm14_colouring_5` and `thm14_BU_5` (Thm14.lean:44, 48);
- d = 6: `thm14_colouring_6` and `thm14_BU_6` (D6Thm.lean:46, 50);
- with explicit thresholds: `d5_colouring` (k ≥ 3), `d5_critical_iff` and `d6_colouring` (k ≥ 4).

**A.3 `stmt_cor73`** (SpecD.lean:33-40). This is faithful to Corollary 7.3 in colouring form, for edges. Point by point:

- **Side conditions.** `1 ≤ d → 2 ≤ K` matches "Fix d ≥ 1 and K ≥ 2".
- **First assumption.** "Every interlacing shape with Σ s_i = 2K is critical" is stated as: for every interlacing edge VW of SG(2K+d,K), SG - VW is (d+1)-colourable. This is equivalent, because a shape is a dihedral orbit of interlacing edges, and the note calls a shape critical when its edges are critical.
- **Second assumption.** "Σ s_i > 2K and all s_i ≤ 2" is stated as `K < k` and `AllCompSmall V.1 W.1`, i.e. no three cyclically consecutive positions in V ∪ W. For d ≥ 1 the components of C_n[V ∪ W] are paths, and all have at most two elements exactly when no three consecutive positions lie in V ∪ W.
- **Conclusion.** All k ≥ K.
- **Colouring form instead of criticality.** Nothing is lost:
  - under `BorsukGraphBound`, the two forms are equivalent for edges of SG(2k+d,k), since χ = d + 2;
  - the colouring form needs no named input, whereas the note's criticality form uses χ(SG(n-2,k-1)) = d + 2 inside Lemma 7.1.
- **The note's finiteness remark** ("s_i ≤ 2 for all i ⇒ k ≤ d") is formalized separately as `three_mul_le_of_not_hasThree` (3k ≤ n).
- **Proof.** `cor73` (Thm14.lean:15-19) is a direct instance of `corL`. The inline term `fun x hx => h3 ⟨x, hx⟩` converts `¬ HasThree` into `AllCompSmall`.

**A.4 Ways in which the Lean development is weaker than the note, and whether this is stated:**
1. **d = 7 is not proved.** D7Thm.lean is a draft whose data modules did not exist when this audit started. This is **not stated** (S1).
2. **The second sentence of Theorem 1.4 is not formalized.** This is stated (SpecD.lean:19-21).
3. **The criticality form depends on the named input `BorsukGraphBound`.** This is stated.
4. **No single theorem collects d ∈ {5, 6}** (N8).

Corollary 7.2 appears only inside the successor step of `corL` and is not stated on its own. Corollary 7.4 is not formalized. Theorem 1.4 needs neither (N7).

## B. Soundness of the reduction to finite checks

**B.1 `colorable_of_certOK`** (Cert.lean:61-101). Correct.

What `certOK` (l. 40-42) checks:
1. `|cols| = |VL|`;
2. every colour is `< m`;
3. every entry p = (mask, colour) of `VL.zip cols` satisfies one of:
   - p is *anchored*: its colour c has an anchor `D[c]`, and the mask contains `D[c]` (l. 28-29);
   - p is compatible with every entry q (`pairOK`, l. 36-37): the two masks intersect, or `{p.1, q.1} = {mask V, mask W}`, or the colours differ.

How the proof builds the colouring:
- **Colour of a vertex A.** It is the colour of some entry with A's mask. Such an entry exists by completeness and equal lengths (`exists_mem_zip_of_mem`) and is picked with `Classical.choose`.
- **Colour range.** Colours are `< m`, so they give `Fin m` and an m-colouring.

Why it is proper. Let A, B be adjacent in SG - VW with equal colours:
- **Both entries anchored:** both masks contain `D[c]`, which contradicts disjointness (`not_disjoint_of_testBit`).
- **Otherwise:** the non-anchored entry is compatible with the other one. The masks have zero `land` (`toMask_land_eq_zero`) and the colours are equal, so `isPair` holds. By `toMask_injective`, {A, B} = {V, W}, which contradicts `deleteEdges_adj`.

Other points:
- **The deleted edge** is exactly s(V, W). `colorable_of_key` (RotMask.lean:69-85) and the key branch of `colorable_of_covAll` (Thresh.lean:70-82) match the certificate's ends to `toMask V.1` and `toMask W.1`.
- **Duplicate or non-vertex masks** in VL only add constraints.
- **m in the data:** the data theorems use m = 6 for d = 5 and m = 7 for d = 6 (`certsOK VLk 6/7 ...`). The final types `Colorable (d + 1)` fix m in any case.

**B.2 `vertsComplete_cycSets`** (Gen.lean:191-192). Correct.
- **Generic proof.** It is proved for all n ≥ 3 and all k, by structural induction (`mem_pathSets`, `mem_cycSets`): split on 0 ∈ S, then on lo ∈ T.
- **Data side.** Each list is identified with the generator by `VLk_eq : VLk = cycSets n k` (`decide +kernel`), and completeness follows (D5/V3-V5, D6/V4-V5, line 13).
- **Only completeness is needed.** That the generator lists nothing but vertices is neither needed nor proved.

**B.3 The mask tests are correct and used in the right direction.**
- **`altOK_of_interlacing`** (Cover.lean:147-165) proves that Interlacing implies `altOK = true`. This is the direction needed: the coverage checks skip pairs that fail `altOK`, so every interlacing edge is among the pairs that must be covered.
  - The underlying `hitIn_of_interlacing` (l. 112-145) argues as follows. A nonempty B guarantees a hit within n - 1 steps. A first hit lying in A would contradict interlacing through `hitAux_some`'s minimality.
- **`noThree_of`** (l. 171-192) proves that `¬ HasThree` (unfolded) implies `noThree = true`. This is also the direction needed: the small checks skip pairs that fail `noThree`.
- **`isRegular_of_regOK`** (l. 194-208) proves that `regOK = true` implies `IsRegular`. This is the direction needed for applying Theorem 1.1.

**B.4 The coverage checks cover every interlacing edge.**

What `covAll n As Bs small reg keys` (Thresh.lean:22-25) requires, for every `a ∈ As` with bit 0 set and every `b ∈ Bs`:
- a and b intersect; or
- the pair fails `altOK`; or
- `small` holds and the pair fails `noThree`; or
- `(a, b)` is a key; or
- `reg` holds and `regOK a` or `regOK b` holds.

How `colorable_of_covAll` (l. 50-87) uses it for an edge VW with 0 ∈ V:
- **The first three exits are impossible:**
  - disjointness gives `land = 0`;
  - interlacing gives `altOK` (B.3);
  - `hsm` together with `noThree_of` rules out the third exit.
- **Key exit:** it yields the certificate with exactly these ends (B.1).
- **Regular exit:** the hypothesis `hm` forces m = n - 2k + 1. Then `colouring` (Theorem 1.1) applies to V or, after `Sym2.eq_swap`, to W.

`covAllR` (RotMask.lean:64-67) differs only in the key exit:
- `memKeyRot` looks for a position i in a (resp. b) such that rotating by `(n - i) % n` sends `(a, b)` (resp. `(b, a)`) to a key.
- `colorable_of_memKeyRot` (l. 87-102) turns this into a colouring of SG - (rV)(rW). It uses `toMask_rotSet`, which says that `rotMask` is the mask of `rotSet`, and pulls the colouring back with `colorable_of_rot`.
- So keys are taken up to rotation and up to exchanging V and W, but not up to reflection.

The `_rot` versions (Thresh.lean:90-106, RotMask.lean:132-148) accept arbitrary V and W:
- they rotate V so that it contains 0 (`exists_rot_zero`; k ≥ 1 comes from adjacency);
- they feed in the rotated masks, which lie in VL by completeness, so `As = Bs = VL`;
- they carry over adjacency (`rotV_adj`), interlacing (`Interlacing.rotSet`) and `¬ HasThree`. The last uses `hasThree_of_rotSet`, in the correct direction.

Consequences:
- **Both orientations are covered.** The theorems quantify over arbitrary V and W, so both orientations of every edge are covered.
- **The chosen rotation does not matter.** The checks quantify over every `a` that contains 0.

Cross-check: the certificate counts equal exactly the numbers of cases left. An interlacing edge is determined by its complement D, and 0 ∈ V ∪ W means 0 ∉ D.

| Case | Keys | Certificates | Why this number |
|---|---|---|---|
| d = 5, k = 3 | literal | 252 | C(10,5) = 252 ordered interlacing edges with 0 ∈ V |
| d = 6, k = 4 | up to rotation | 217 | (C(14,6) + C(7,3))/14 = 217 rotation classes of 6-subsets of C_14 |
| d = 5, k = 4 (small) | literal | 24 | edges with 0 ∈ V whose complement D has all gaps ≤ 2 |
| d = 6, k = 5 (small) | literal | 35 | edges with 0 ∈ V whose complement D has all gaps ≤ 2 |
| d = 5, k = 5 (small) | none | 0 | `cov5` with `reg = true`: all such edges are (2,1)^5 and have a regular end |

The kernel enforces coverage either way. The agreement only confirms that the lists are what the docstrings say.

**B.5 `corL`, `interlacing_pre` and `three_mul_le_of_not_hasThree`.**

**`corL`** (CorL.lean:192-219) is a correct induction.
- **Induction scheme.** It is `Nat.le_induction` on k ≥ K, with motive `∀ n, n = 2k + d → ∀ V W : SGVert n k, ...`.
- **The type question.** `lemmaC` returns V′ and W′ of type `SGVert (n - 2) (k + 1 - 1)`.
  - The induction hypothesis is applied at `n - 2`, and the side equation `n - 2 = 2k + d` is discharged by `omega`.
  - `k + 1 - 1` reduces definitionally to `k`.
  - So the types `SGVert (n-2) (k-1)` and `SGVert (2(k-1)+d) (k-1)` are reconciled by a propositional equation on `n`, with no cast and no transport.
- **Case split.** If `HasThree` holds, `three_cases` puts the three consecutive positions in the pattern V W V or W V W, because both ends are independent sets.
- **Applying Lemma 7.1.** Its hypotheses hold here: 2 ≤ k + 1, and 2(k+1) + 1 ≤ n because d ≥ 1.
  - In the W V W case, `lemmaC` is applied to (W, V). Interlacing is passed as `⟨hil.2, hil.1⟩`, and the result is converted back with `Sym2.eq_swap`.
  - The colouring transfer is `lemmaC`'s last conjunct (SpecC.lean:37-38).
- **Otherwise** the small hypothesis applies at k + 1 > K.

**`interlacing_pre`** (l. 48-124) states exactly what the proof of Corollary 7.2 needs: contracting at x ∈ V, x+1 ∈ W, x+2 ∈ V keeps the edge interlacing. It compiles.

**`three_mul_le_of_not_hasThree`** (l. 141-188) is correct. Every window of three consecutive positions meets D = (V ∪ W)ᶜ. Summing over the n windows gives n ≤ 3|D| = 3(n - 2k), hence 3k ≤ n.

**B.6 `isRegular_of_noThree_eq`** (SmallReg.lean:28-111). Correct.
- **Counting.** With n = 3k we have |D| = k. The window sums total 3k = n, and every window sum is ≥ 1, so every window contains exactly one position of D.
- **Excluding a window that misses V.** There are three cases, by the position of its D element:
  - D first: the other two positions lie in W, which contradicts the independence of W;
  - D in the middle: the outer positions are two elements of W at forward distance 2, and interlacing would need an element of V at distance 1, which lies in D;
  - D last: the first two positions are consecutive elements of W, again a contradiction.
- **Arguments in the d = 6 call.** `n = 3 * 6` and `1 ≤ 6` are discharged by `omega`.

**B.7 Assembly in `D5Thm`/`D6Thm`.** Correct.

| Range | d = 5 (K = 3 = ⌊5/2⌋+1) | d = 6 (K = 4 = ⌊6/2⌋+1) |
|---|---|---|
| k = K | `d5_base` (l. 25-31): `covAll`, literal keys, `small = reg = false`, every interlacing edge | `d6_base` (l. 18-24): `covAllR`, keys up to rotation, `small = reg = false` |
| K < k ≤ d | `d5_small` (l. 33-45): k = 4 by certificates (`small = true`); k = 5 by `cov5` (`reg = true`, empty certificate list, `hm` closed by `rfl`: 6 = 15 - 10 + 1) | `d6_small` (l. 26-38): k = 5 by `covAll` with `small = true`; k = 6 by `isRegular_of_noThree_eq` and `colouring` (rewritten with `n - 12 + 1 = 7`) |
| k > d | vacuous for the small hypothesis: `three_mul_le_of_not_hasThree` gives k ≤ 5, so `interval_cases` produces only k = 4, 5 | the same with k ≤ 6, giving k = 5, 6 |

At k > d every edge has `HasThree`, so `corL` handles it by contraction.

The `corL` calls are `corL 5 3` and `corL 6 4`, with `n := 2k+d` and `rfl`. The thresholds are: d/2 < k means 3 ≤ k for d = 5 and 4 ≤ k for d = 6 (`omega`).

This matches Section 8: K = ⌊d/2⌋ + 1, small shapes only for k ≤ d, and one regular-end shape at k = d.

**B.8 `thm14_BU_of_colouring`** (Thm14.lean:21-41). Correct.
- **"Only if".** `ST20_BU hBU (2k+d) k V W hadj hnot hcrit` (ST20 Theorem 20, from FromBU) contradicts a critical edge that is not interlacing.
- **"If".**
  - `schrijver_BU hBU (2k+d) k hk1 _` gives `premise_LS`, i.e. ¬ Colorable (2k+d-2k+1). It is rewritten to ¬ Colorable (d+1). Here k ≥ 1 comes from `card_pos_of_adj`.
  - The colouring gives χ(G - e) ≤ d + 1 < χ(G).
- **Hypotheses.** Both library results are proved from `BorsukGraphBound`, and no other hypothesis is introduced. `d5_critical_iff` (D5Thm.lean:54-73) repeats the same argument for d = 5.

## C. Hygiene

- **Forbidden constructs.** None of the following occurs in any new module, any data module or either axiom-check file: `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `macro`, `elab`, `syntax`, `run_cmd`, `implemented_by`, `extern`, `unsafe`, `opaque`, `ofReduceBool`.
  - Across the whole library (excluding SGCrit/D7/, which I did not read), the only `set_option` lines are `maxHeartbeats` in the earlier modules SixC.lean:76 and SixD.lean:22, 186, 277, 371.
- **Finite checks.** All of them are `decide +kernel`.
- **Instances.**
  - Two `LeftCommutative` instances, needed for `Multiset.foldr`, with real proofs (Mask.lean:19, Gen.lean:17).
  - One `Decidable (VertsComplete ...)` instance, by `infer_instance` (Cert.lean:20-21). It is unused (N5).
  - None of them can fake a proof.
- **Imports.** Only SGCrit modules and `Mathlib.Data.Nat.Bitwise`. The statement module SpecD imports only Spec4, so the statements can be read without the proofs.
- **Other files in SGCrit/.**
  - CovChunks.lean contains two `simp` lemmas. It is used only by the d = 7 draft.
  - The Probe files are scratch files (N6).
  - D7Thm.lean imports modules that did not exist when this audit started (S1).

## D. Documentation

**What is in order.**
- No docstring in the new modules cites internal documents or paths.
- They use "named input" / "with no named input" consistently.
- None of "unconditional", "premise-free" or "named premise" occurs anywhere in the library.
- The docstrings of Mask, Gen, Cover, RotEdge, RotMask, Thresh, CorL and SmallReg describe their contents accurately, including the direction of each specification lemma.

**Inaccuracies and omissions.**
- d = 7 (S1);
- stale text about version 3 and "Lemma C'" in the root module, SpecC and Contract, and the double use of "version 4" (S3);
- the side conditions in the `stmt_cor73` docstring (N1);
- "cycle induced on V ∪ W" (N2);
- "first sentence, colouring form" (N3);
- the Thm14 title (N4);
- the Cert wording (N5);
- the difference from the route of Section 8 (N7).

## E. What is not formalized

| Item | Listed in the documentation? |
|---|---|
| Second sentence of Theorem 1.4: non-critical witnesses at k = ⌊d/2⌋ ([ST20, Theorem 26] for d = 5; LRAT proofs checked outside Lean for d = 6, 7) | Yes, SpecD.lean:19-21 |
| d = 7 | **No.** SpecD.lean:6-8 says the note proves d ∈ {5, 6, 7}, and nothing says Lean covers only d = 5, 6 (S1) |
| Corollary 7.2 as a statement of its own; Corollary 7.4; the shape counts and the specific colourings of Section 8 | Not listed. None is needed for Theorem 1.4; listing them is optional (N7) |

## Findings

### BLOCKING

None.

### SHOULD-FIX

**S1. d = 7 is not formalized, and the documentation does not say so. The d = 7 draft presents its results as established.**

*Where:*
- SGCrit/SpecD.lean:6-9 and 19-21;
- SGCrit/Thm14.lean:7-10;
- SGCrit/D7Thm.lean:1-3, 7-15 and 45-55.

*Problem:*
- The module docstring of SpecD says the note proves Theorem 1.4 for d ∈ {5, 6, 7}, and lists only the second sentence as not formalized.
- Only d = 5 (Thm14.lean:44, 48) and d = 6 (D6Thm.lean:46, 50) are proved.
- D7Thm.lean imports SGCrit.D7.Cov4/Cov5/Cov6. These did not exist when this audit started and were being generated while it ran, so `thm14_colouring_7` and `thm14_BU_7` are not in any recorded build.
- The draft's docstrings nevertheless state `d7_colouring` "with no named input".
- The request (E) requires d = 7 to be listed as not formalized when it is not included.

*Fix:*
- Add to SpecD's module docstring, and to the root docstring: "Formalized for d = 5 (`thm14_colouring_5`, `thm14_BU_5`) and d = 6 (`thm14_colouring_6`, `thm14_BU_6`); d = 7 is not formalized."
- Until the d = 7 data modules exist and the module builds, either move D7Thm.lean out of SGCrit/ or start its docstring with "Draft, not built".
- When d = 7 is completed, update both places and the axiom check (S2).

My structural check of the draft: it mirrors D6Thm.
- Base K = 4 by `covAllR_rot`.
- k = 5, 6 by `covAllR_rot` with `small = true`.
- k = 7 = d by `isRegular_of_noThree_eq` and `colouring`, with 21 - 14 + 1 = 8.
- Then `corL 7 4`, and `thm14_BU_7` via `thm14_BU_of_colouring`. The threshold 7/2 = 3 < k gives k ≥ 4.

**S2. The Theorem 1.4 results are not in the default build and have no axiom check. The tree was not frozen.**

*Where:*
- SGCrit.lean:1-8;
- lakefile.toml:3 and 14-15;
- AxiomsCheck/AxD5.lean:1-13.

*Problem:*
- **Default build.** The `SGCrit` library has no globs, so `lake build` compiles only modules reachable from SGCrit.lean. That file imports none of SpecD, Thm14, D5Thm or D6Thm.
- **What it reaches.** AxD5 pulls in D5Thm, so `d5_colouring` and `d5_critical_iff` are built by default.
- **What it misses.**
  - `cor73`, `thm14_BU_of_colouring`, `thm14_colouring_5` and `thm14_BU_5` (Thm14.lean);
  - all of D6Thm.lean and D6/\*.
- **Axiom check.** The recorded `#print axioms` covers only the d = 5 ingredients. There is nothing for:
  - `thm14_BU_5`, `thm14_BU_6`, `thm14_colouring_6`, `d6_colouring`, `cor73`;
  - `colorable_of_covAllR_rot`, `isRegular_of_noThree_eq`;
  - the D6 data lemmas.
- **What inspection shows.** There is no `axiom`, `sorry` or `native_decide` anywhere in the library, and the finite checks use only `decide +kernel`. So the axioms can only be the standard three. The record should still show this directly.
- **Unfrozen tree.** The D6 data were rewritten at 16:55 UTC, and the tree was still changing during this audit. The record should therefore be tied to file checksums.

*Fix:*
- Add `import SGCrit.D6Thm` to SGCrit.lean; it imports Thm14 and D5Thm. Alternatively, add an AxiomsCheck/AxD6.lean that imports it.
- Add `#print axioms` for: `SGCrit.cor73`, `SGCrit.thm14_BU_of_colouring`, `SGCrit.thm14_colouring_5`, `SGCrit.thm14_BU_5`, `SGCrit.d6_colouring`, `SGCrit.thm14_colouring_6`, `SGCrit.thm14_BU_6`, `SGCrit.colorable_of_covAllR_rot`, `SGCrit.isRegular_of_noThree_eq`, `SGCrit.D6.cov4` and `SGCrit.D6.C4_ok`.
- Rebuild from clean on a frozen tree, and keep the log together with per-file SHA-256 sums.

**S3. Stale version text: the root module and the Lemma 7.1 files still describe version 3 of the note.**

*Where:*
- SGCrit.lean:10-35, especially :21, :30-32 and :33-34;
- SGCrit/SpecC.lean:4, 6-7 and 29;
- SGCrit/Contract.lean:5 and 286;
- SGCrit/Spec4.lean:5 and SGCrit/Spec5.lean:4, 10.

*Problem:*
- **Theorem 1.4 is missing from the root docstring.** It does not mention Corollary 7.3 or Theorem 1.4 (SpecD, Thm14, D5Thm, D6Thm) at all.
- **Version 3 described as current.** The root docstring says "the note is unchanged, version 3" and "A contraction lemma, intended for a later version of the note (it is not in version 3)". SpecC and Contract call Lemma 7.1 "Lemma C'" and repeat the "not in version 3" sentence. Version 4 has it as Lemma 7.1, and the new modules cite it that way (CorL.lean:7).
- **"Version 4" now means two different things:**
  - "version 4 of this Lean record (the note is unchanged, version 3)" in Spec4.lean:5 and Spec5.lean:4;
  - "the note, version 4" in SpecD.lean:4.
- **Old section number.** In version 4 the SG(12,4) example ("Interlacing edges") is in Section 9, not Section 7 (SGCrit.lean:30-32, Spec5.lean:10).
- **Old title.** The earlier Spec files give the note's version-3 title.

*Fix:*
- Add a paragraph on version 4 of the note to the root docstring, covering:
  - Lemma 7.1 in SpecC/Contract;
  - Corollary 7.3 as `cor73`;
  - the Theorem 1.4 statements in SpecD, d = 5 in Thm14/D5Thm, d = 6 in D6Thm;
  - the named input `BorsukGraphBound`;
  - what is not formalized.
- Rename "Lemma C'" to "Lemma 7.1 of the note (version 4)" and drop "not in version 3".
- Add a one-line map between Lean-record versions and note versions, including the change of title.
- Change "Section 7" to "Section 9" wherever version 4 is meant.

### NIT

**N1.** SGCrit/SpecD.lean:11-14.
- *Problem:* the docstring of `stmt_cor73` omits the side conditions d ≥ 1 and K ≥ 2. The definition (l. 34) and the note both have them.
- *Fix:* begin the bullet with "For d ≥ 1 and K ≥ 2: ...".

**N2.** SGCrit/SpecD.lean:26-27.
- *Problem:* "components of the cycle induced on V ∪ W" is inaccurate. C_n[V ∪ W] is a union of paths (since d ≥ 1), not a cycle.
- *Fix:* "All components of C_n[V ∪ W], the subgraph of C_n induced by V ∪ W, have at most two elements; for d ≥ 1 this means that no three cyclically consecutive positions lie in V ∪ W."

**N3.** SGCrit/SpecD.lean:15-16 and 42-43; SGCrit/Thm14.lean:7-8.
- *Problem:* "Theorem 1.4, first sentence, colouring form" overstates what the statement covers. The colouring statement is only the "if" direction; "only if" has no colouring form and appears only in `stmt_thm14_BU`.
- *Fix:* write "colouring part (the 'if' direction)", as Spec2 does for Theorem 1.2.

**N4.** SGCrit/Thm14.lean:5 and 10.
- *Problem:* the title says "the statements", but the statements are in SpecD and this module contains proofs. Line 10 names only d = 5.
- *Fix:* retitle it "Corollary 7.3 and Theorem 1.4: proofs (`cor73`, transfer to criticality, d = 5)", and add "d = 6: SGCrit.D6Thm".

**N5.** SGCrit/Cert.lean:6-7 and 20-21.
- *Problem:*
  - "completeness is checked against Mathlib's `powersetCard`" is inaccurate. `VertsComplete` is *defined* with `powersetCard` and *proved* for `cycSets` (Gen.lean:191); it is not checked.
  - The `Decidable` instance is unused.
  - "A certificate is a list VL ... and a list cols" does not match `Cert`, which is (V mask, W mask, anchors, colours) (Thresh.lean:27-28).
- *Fix:* reword along these lines, and drop or mention the unused instance.

**N6.** SGCrit/Probe3.lean, Probe35.lean, ProbeP2a-d.lean.
- *Problem:* these are scratch files in the library's source directory. They contain:
  - top-level definitions outside any namespace (`orPow`, `cs`, `ind`, `msk`, `verts`, `L11`, ...);
  - `#check` commands;
  - `example`s proved by `decide +kernel`;
  - `import Mathlib`.

  No module imports them, so they do not affect the results. Still, `lake build SGCrit.ProbeP2a` would build them.
- *Fix:* move them out of SGCrit/ before release.

**N7.** SGCrit/SpecD.lean:3-22, D5Thm.lean:4-12, D6Thm.lean:7-14.
- *Problem:* the docstrings do not say that the Lean route differs from Section 8.
  - At k = K, Lean certifies every interlacing edge directly: 252 certificates for d = 5, k = 3, and 217 for d = 6, k = 4 (one per rotation class).
  - The note instead colours 12 resp. 26 shapes and covers the rest by Corollary 7.2 from levels K - 1 and K - 2.
  - So the Lean certificates are not the note's 22 resp. 63 colourings.
  - Corollary 7.2 is used only inside `corL`, and Corollary 7.4 is not formalized.
- *Fix:* add one sentence saying this. It also helps readers reconcile the Lean data with the table in Section 8.

**N8.** SGCrit/D6Thm.lean; SGCrit/D5Thm.lean:52-73.
- *Problem:*
  - No single theorem states the formalized part of Theorem 1.4 (d ∈ {5, 6}).
  - `d5_critical_iff` repeats the proof of `thm14_BU_of_colouring`.
- *Fix (optional):*
  - add `theorem thm14_BU_5_6 : stmt_thm14_BU 5 ∧ stmt_thm14_BU 6` to D6Thm;
  - make `d5_critical_iff` a one-liner `thm14_BU_5 hBU k (by omega) V W hadj`.

**N9.** SGCrit/SpecD.lean:28-30 vs SGCrit/RotEdge.lean:17-19.
- *Problem:* `AllCompSmall` and `HasThree` express the same condition: `AllCompSmall V W` is `¬ HasThree V W` unfolded. The only bridge is an inline term at Thm14.lean:19.
- *Fix (optional):* add a lemma `AllCompSmall V W ↔ ¬ HasThree V W` next to the statement, so that readers see the condition used by `corL` is the one in `stmt_cor73`.

## Verdict

**SOUND WITH FIXES.**

- `stmt_thm14_colouring d` and `stmt_thm14_BU d` state the first sentence of Theorem 1.4 faithfully (the colouring part with no named input; the criticality form with `BorsukGraphBound` as the only named input).
- They are proved for d = 5 and d = 6, from kernel-checked data through a reduction I found sound.
- `stmt_cor73` is a faithful colouring form of Corollary 7.3 for edges.
- No BLOCKING issue was found.
- Before release:
  - the documentation must say that d = 7 is not formalized (S1);
  - the Theorem 1.4 modules must be built by default and axiom-checked on a frozen tree (S2);
  - the root, SpecC and Contract docstrings must be brought up to date for version 4 (S3).
