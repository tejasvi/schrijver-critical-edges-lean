# Audit 6B: Lean formalization of Section 9 of the note, version 5 (Theorem 1.5, `QG(n,k) = XG(n,k)`)

## Header

**Object.** The new modules `SGCrit/QGXG/{Basic,Const,Move,L2,L2b,L2c,L3,L3b,L4a,L4b,L4c,Base,Rec,Thm15}.lean` and
`SGCrit/SpecF.lean`, plus the changed `SGCrit.lean` and `AxiomsCheck/SGCritAxioms.lean`, all under
the Lean tree (`lean/` in this release).

**Ground truth.** The note, version 5 (the `main.tex` of version 5 of the note): Theorem 1.5 (line 87) and
Section 9 (lines 365–502). The request puts Lemma 9.8 at lines 470–482. In this file (sha256 below, which matches the
request's `a7ffcfcd…`) Lemma 9.8 is at lines 459–477 (statement 459–471, proof 473–477) and Lemma 9.9 at lines 479–487.
Line numbers below refer to the file.

**Method.** Read-only. I built nothing, ran no Lean, and used no external service.
1. I read the note's introduction (lines 1–92) and Section 9 (lines 365–502) in full.
2. I read in full: `Basic`, `Const`, `Move`, `L2`, `Base`, `Rec`, `SpecF`, `Thm15`, `SGCrit.lean` and the axiom check.
   For `L2b`, `L2c`, `L3`, `L3b`, `L4a`, `L4b` and `L4c` I read every declaration's statement, every docstring, the
   top-level case splits, and the setup lemmas and structures (`Case3`, `case3_setup`, `L4Setup`, `cs_shift`,
   `F_shift`, `cs_moveB`, `cs_move`). I did not re-check the long per-case proof bodies (`L2_case3A/B`, `L3_case1/2`,
   `L4_x1`, `L4_noone`) line by line. The kernel checked them (see below), and I re-derived by hand the mathematics
   they encode: the invariant, and the control pairs that are kept, dropped or added in each case.
3. I compared sha256 sums with the build record and read the build outputs in the build records of development build 23.
4. I grepped Mathlib's `SimpleGraph/Coloring/Vertex.lean` for `chromaticNumber` (type `ℕ∞`) and
   `chromaticNumber_mono`.
5. I grepped the 17 files for hygiene keywords and for docstring vocabulary.

**sha256 of the files read**

| sha256 | file |
|---|---|
| `a7ffcfcd74b004f6529e631172a5dd7f30e7e65cd4e495f94bbb8e80914e2187` | the `main.tex` of version 5 of the note |
| `920f7e488300edb9f8d6904e46da7c2805c38fa4af632c0987cfe8e84343c93d` | the review request |
| `0a40a4d6ca40a55f01cd319ccbd457a6c881bca890433c081299361466f6b645` | `SGCrit/QGXG/Basic.lean` |
| `7fa29388df8d15ca659ec817cf5a6c889361360a4b77859c8b416db57fff7c5b` | `SGCrit/QGXG/Const.lean` |
| `e7576a80c6e0f2062122edea5f9c8d9f5554a02404ff11137f91d4a87e001567` | `SGCrit/QGXG/Move.lean` |
| `62ec1dc5b908cf3c13a7f1d87db4e0e0634c7d9c42efba7b0d33ec2a74bff8d9` | `SGCrit/QGXG/L2.lean` |
| `a2572934a80057df86d4cc8c7a0122dbc24f8e1ce7634a84680e168ce887ba73` | `SGCrit/QGXG/L2b.lean` |
| `13b1025694789c0635fb61e4b47fef5f23985d5318653d32b26c7405375ca450` | `SGCrit/QGXG/L2c.lean` |
| `2a69994c21f99f6912ada202637c86e796102a747d37c63c57e9218704e940f9` | `SGCrit/QGXG/L3.lean` |
| `8676a5533eded9a395642f527d99714bcce58892159e093f2d129c1f2b1a0591` | `SGCrit/QGXG/L3b.lean` |
| `3818fbf5cdff5995b9df18d24c5170d074eab528447f66b20aab2786f369e66d` | `SGCrit/QGXG/L4a.lean` |
| `5726e242b82617e42db962f34b2a534b32c3d3ce993407d7cb56de3251a7bb9d` | `SGCrit/QGXG/L4b.lean` |
| `9083a4f5e5938b152c8e5acb2bcb66c8cef473eb523a3a37d18641e3b84cc805` | `SGCrit/QGXG/L4c.lean` |
| `99c62b449df179366be1114496f525e2d0d5253fc8242999affe525c0299ae6b` | `SGCrit/QGXG/Base.lean` |
| `bd97154add32c9b3181953a4bdeaf4e3c23016ec93307ded4beb5ba305d1e095` | `SGCrit/QGXG/Rec.lean` |
| `fab03d0d97b95fbd47eb0a025e056c1df8ab3c34be6b70400196a6f4bf392ffe` | `SGCrit/SpecF.lean` |
| `9ccc091851b4e6aafc3300fb0ecf9913253fa6d864c7a70e2eec2feef115274b` | `SGCrit/QGXG/Thm15.lean` |
| `e3dc2d6a68be3eeb7fea30db8699d676ff7ce225bc572a7fbee3dea0cfcc5386` | `SGCrit.lean` |
| `224f5a02b93e55cc9e798ae0ce6d92e14c85f069a328a5a816c31fd5059acd6b` | `AxiomsCheck/SGCritAxioms.lean` |
| `ff95dab9ba60dcfad1a263599a4efac3c0843c873a8d57f5156a9c959e383ce4` | `lakefile.toml` |
| `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c` | `lean-toolchain` |
| `a05d078a24ba356d281b304e89098e2ef9fdfc6a19480d467c23cf34b0ec712c` | development build 23: RESULTS.txt |
| `5ffc41f05d0d325068ccf5f3c321ef41d1ac9a804137b5cb2f31500b4e479a0b` | development build 23: AxiomsCheck_SGCritAxioms.out |
| `7d3190c12e21d909ff678a0998adb0a2a0de0013b5708e35cafa92442f388ef7` | development build 23: SGCrit_QGXG_Rec.out |
| `9a803967ff799b1d5d47ecb14b1028e59436c7dbf5fdd3ad6071b7ca7cd71549` | Mathlib `Combinatorics/SimpleGraph/Coloring/Vertex.lean` (grep only) |

The other 16 `.out` files in development build 23 are empty. I read only the command lines and exit codes from the `.time`
files.

## Build evidence

* The 17 sha256 sums recorded in `RESULTS.txt` are exactly those of the 17 files reviewed.
* All 17 compile steps have `rc=0`. The compiler flags are `-DElab.async=false -DautoImplicit=false
  -DrelaxedAutoImplicit=false --threads=1`; none of them weakens checking.
* 16 of the 17 `.out` files are empty. `SGCrit_QGXG_Rec.out` holds one linter warning, an unused variable `hk` at
  `Rec.lean:48:26` (N1).
* In the axiom report, all 12 new lines (`parity`, `profile`, `L1`, `L2`, `L3`, `cor_L3`, `L4`, `disj`, `qg_sub_xg`,
  `qg_le_xg`, `thm15`, `qg_adj_iff`) depend only on `[propext, Classical.choice, Quot.sound]`. The lemmas not listed
  (`altOK_iff_const`, `almostInter_symm`, `almostInter_one`, `almostInter_odd`, `g_isV`) are dependencies of `thm15`,
  so the report covers them too.
* The QGXG chain imports only Mathlib (`Order.Interval.Finset.Nat`, `Data.Finset.Max`, `SimpleGraph.Coloring.Vertex`,
  `SimpleGraph.DeleteEdges`) and its own modules. It does not depend on the rest of `SGCrit`.

## A. Definitions

| Lean (file:line) | Note (lines 369–383, 396) | Difference | Does it matter? |
|---|---|---|---|
| `IsV n k A` (Basic:29) | `V(n,k)`, independent `k`-subsets of `C_n` | linear non-adjacency `x+1 ∉ A` plus `¬(n ∈ A ∧ 1 ∈ A)` | No. Equivalent for `n ≥ 2`. |
| `IsPair` (Basic:33) | pair: disjoint `A,B ∈ V(n,k)` | none | — |
| `Gap S x y` (Basic:37) | `y` follows `x` cyclically in `S` | requires `x ≠ y`; the wrap gap is `(max S, min S)` | No, since `|S| = 2k ≥ 2`. |
| `inGap x y z` (Basic:42) | `z` in the open cyclic interval `(x,y)` | in the wrap case it is also true at `z = 0` and `z > n` | No. It is evaluated only at `c_i ∈ [1,k-1]` and `d_i ∈ [k+1,n]`. |
| `inDC c d z` (Basic:47) | `z ∈ [d,c] = [d,n] ∪ [1,c]` | `d ≤ z ∨ z ≤ c`; also true at `z = 0` and `z > n`; correct only when `c < d` | No. It is evaluated at points of `A ∪ B ⊆ [1,n]` (and at new points `≤ n`), and (C1)/(C2) force `c < d`. |
| `xcnt P x y` (Basic:56) | `|X(Π) ∩ (x,y)|` | counts the `c`'s and the `d`'s separately, with multiplicity | No. In a control system the `c_i` are distinct, the `d_i` are distinct, and `c_i ≤ k-1 < k+1 ≤ d_j`. |
| `SwIn P A z` (Basic:61) | `z ∈ A ▵ ([d_1,c_1] ∩ S) ▵ …` | `z ∈ A ↔ cnt P z` even | Exact for `z ∈ S`, the only points where it is used. |
| `CS n k A B P` (Basic:65–79) | (C1)–(C4) | a list, with `Pairwise (<)` on the `c`'s and `Pairwise (>)` on the `d`'s | Exact. The pairing of `c_i` with `d_i` by index is kept. |
| `AltOK A B P` (Basic:83) | "switching gives an interlacing pair" | "any two consecutive elements of `S` end up in different sets" | Exact. The note itself uses this form when `|A| = |B|`. It also forces the switched sets to be vertices: two elements of `S` adjacent in `C_n` are consecutive in `S`, and alternation around `2k` points gives `k` in each set. So "is a pair" is captured as well. |
| `Alternator`, `AlmostInter` (Basic:87, 90) | alternator; almost-interlacing pair | none | — |
| `core`, `cl` (Move:15, 18) | `core(A)`, `A⟨m⟩` | `A.sup id` for `max A` | Exact for non-empty `A`. |
| `shift`, `g` (L4a:14, 17) | `Y+1`, `g_m(Y)` | natural-number subtraction `m - 2` | Exact for `m ≥ 3`, which holds wherever it is used. |
| `g' n k P` (Rec:61) | `g'(P)` (Lemma 9.8) | tests `IsV (n-3) k P` instead of `P ∉ V_+(n-2,k)` | Equal on `V(n-2,k)` by `V_0(m,k) = V(m-1,k)` [KS17, Lemma 3]; see C. |
| `Ival`, `I k j` (Rec:18, 21) | `I_j = {j, j+2, …, j+2k-2}` in `C_{2k+1}` | reduced into `[2k+1]`, with `I_{2k+2} = I_1` | Exact; I checked `k = 2` and the wrap case. |
| `XG n k` (SpecF:32) | `XG(n,k)` | `A ≠ B` is redundant for `k ≥ 1` | Exact relative to the note. |
| `QG EK n k` (SpecF:39) | `QG(n,k)`, with "`AB` is an edge iff `(A,B) ∈ EK(n,k)`" (line 457) | the symmetric closure of `EK n k`, restricted to `Vtx n k` | Exact for the real family, which is symmetric and labelled by vertices. Nothing is lost by the restriction: `qg_sub_xg` shows that every pair in `EK n k` is a pair of vertices. |

**Non-degeneracy.** With `P = []`, `AltOK` fails for a non-interlacing pair. For example, `A = {1,3}` and `B = {5,7}` in
`C_7` admit no control pair at all (the only possible `c` is `1`, which lies in `A`), so this pair is not
almost-interlacing. Every interlacing pair is almost-interlacing with `P = []`. So `XG` is neither empty nor all of
`SG`.

**Conclusion for A.** The definitions faithfully render lines 369–383 and 396. `XG` is the graph of the note. The note
identifies it with the graph of [KS2] (lines 367, 379); that identification is not formalized (S1).

## B. Lemmas 9.1–9.7 and 9.9

| Note | Lean | Statement check |
|---|---|---|
| 9.1 parity (382) | `parity` (Basic:121) | Faithful. "Same one of `A`, `B`" is rendered as `x ∈ A ↔ y ∈ A` for `x, y ∈ S`. |
| 9.2 profile (392) | `profile` (Basic:159) | Faithful. `A.filter (d ≤ ·)` equals `[d,n] ∩ A` because `A ⊆ [n]`. |
| 9.3 (399) | `L1` (Basic:221), `almostInter_succ` | Faithful, with the index shift `n-1 ↦ n`: from `C_n` to `C_{n+1}`, all `d_i ≤ n`. |
| 9.4 (407) | `L2` (L2c:356) | Faithful: `k ≥ 2`, `n = m+1 ≥ 2k+2`, and the first set is the one changed. |
| 9.5 (425) | `L3` (L3b:254) | Faithful: `n ∈ A`, `n-1 ∉ A ∪ B`, `B ∈ V(n-2,k)`, and the second set is the one changed. |
| 9.6 (437) | `cor_L3` (L3b:284) | Faithful: `Z ∈ V(n-2,k)` is rendered as `IsV (m-1) k Z` with `n = m+1`. |
| 9.7 (445) | `L4` (L4c:502) | Faithful: `(k-1)`-sets in `C_{n-2}`, `a, b ∈ {n-1,n}`, the images assumed to be disjoint vertices, conclusion for `(g_a Q, g_b P)`. |
| 9.9 (480) | `disj` (Rec:107) | Weaker as a stand-alone lemma, with no effect on Theorem 1.5 (see below). |

**`disj` versus Lemma 9.9.** The note assumes only that the pairs in `EB(n-2,k-1)` are disjoint. Its proof also uses
that labels are vertices: `P, Q ∈ V(m,k')`, so that [KS17, Lemma 5] applies, and `m ∉ Q` for
`(P,Q) ∈ EK(m-1,k')`. In the note this comes from the construction. Since `EK` and `EB` are abstract in Lean, both
facts become hypotheses: `hB` (`IsPair`, not just disjointness) and `hK` (the pairs in `EK(n-3,k-1)` are pairs).
`qg_sub_xg` discharges both from the induction hypothesis at `n-2` and at `n-3` (Rec:325–330). Only the vertex part of
`hK` is used (`.1` and `.2.1.1`); its disjointness part is not. The docstring states the extra hypothesis (N3 asks for
the reason to be stated too). `g_isV` (Base:167) proves the part of [KS17, Lemma 5] that the note uses, so that citation
disappears from the formal record.

**Soundness.** Every proof is kernel-checked, and I found no meta-level escape (E). In addition I re-derived the
following.
* **`altOK_iff_const` (Const:93).** Since `c < d`, `cnt = cD + cC`. `SwIn x` holds iff `ind A x + cnt x` is odd. The rank
  `rk` grows by `1` across an inner gap and changes by `1 - |S|` across the wrap gap; that is odd exactly when `|S|`
  is even. So "different sets across a gap" is equivalent to "`F` has the same parity at both ends". The forward
  direction is a strong induction along predecessors. Both side conditions (`c_i < d_i` and `|S| = 2k` even) are
  supplied by `altOK_iff_F` (Move:37) from `CS` and `IsPair`, and the lemma is applied in the right direction. It is
  correct.
* **`L2` case split (L2c:361–373).** The cases are `1 ∈ C`; `1 ∉ C` with `B ≤ max C`; and `b > max C` with `u ∈ C` or
  `u ∈ B`. These are the note's four cases. The alternator is kept, kept, has `(1, d_1)` dropped (`Case3.prof` encodes
  "`d_i > u` forces `c_i = 1`"), or gains `(1, c*)`, exactly as in the note.
* **`L3` (L3b:258–263).** If `1 ∈ B`, the pair `(1, n-2)` is added; if `1 ∉ B`, the alternator is kept. `L3_case2` is
  proved without the hypothesis `1 ∉ B`, which makes it a stronger lemma; that is fine.
* **`L4` (L4c:506–510).** The cases are `a-2 ∈ Q` (`x = 1`), `b-2 ∈ P` (`y = 1`, by `almostInter_symm`), and neither
  (`L4_noone`: the shifted alternator, plus `(1, n-2)` when `ℓ+1` lies in the wrong set). This matches the note.
  `cs_shift` requires `d_i ≤ m-2`, which is Lemma 9.2 in `C_{n-2}` (`l4_setup`).
* **`disj` (Rec:137–264).** The exceptional cases (i) and (ii) are exactly the note's. For `k = 2` they are excluded
  through `KSRec.one`; for `k ≥ 3`, through the four branches of `KSRec.step`. The final split over the values of `x`
  and `y` matches the note. I re-checked the failure analysis by hand: `x ∈ {1,n}` never lies in `P+1`, `y = n-1`
  lies in `Q+1` iff `m ∈ Q`, and `x = y` arises only in cases (i) and (ii).
* **`qg_sub_xg` (Rec:269).** This is the note's induction. `k = 1` goes through `one`/`swap`/`base` and
  `almostInter_one`. The base `n = 2k+1` uses `almostInter_odd` with `I_pair`. For `E_1`–`E_4` it uses `L1`, `L2`,
  `cor_L3`, and `disj` + `L4`. Symmetry comes from `almostInter_symm`.

## C. The named input `KSRec` (Rec:67–81)

| Field | Lemma 9.8 | Relation |
|---|---|---|
| `base` | (1), first half: `EK(2k+1,k)` = the pairs `(I_j, I_{j±1})` | Inclusion `⊆`. `(I_j, I_{j-1})` appears as `(I_{j'+1}, I_{j'})`, and `j = 1` uses `I_{2k+2} = I_1`. |
| `one` | (1), second half: `EB(n,1) = EK(n-1,1) ∪ {({n},{b})}`, `n ≥ 4` | Inclusion `⊆`. |
| `step` | (2): `EB(n,k) ⊆ E_1 ∪ E_2 ∪ E_3 ∪ E_4`, `k ≥ 2`, `n ≥ 2k+2` | Same inclusion. In `E_3`, "nonsingular" is dropped and `V_0(n-1,k)` is replaced by `V(n-2,k)`. `E_4` uses `g'` as in A. |
| `swap` | (3): `EK = EB ∪ EBᵀ`, `n ≥ 2k+2` | Only `⊆`. |

* **Is it a consequence of Lemma 9.8?** Yes, given two facts.
  * The first is [KS17, Lemma 3], `V_0(m,k) = V(m-1,k)`, which the note recalls on line 457. It is used for `E_3` and,
    in both directions, for `g'`.
  * The second is that the labels of `QB(n-2,k-1)` are vertices of `SG(n-2,k-1)`. This holds by the construction of
    [KS17], and the note takes it for granted. It is needed only so that Lean's `g'`, which uses `g_n` for every
    `P ∉ V(n-3,k-1)`, agrees with the note's "`g_{n-1}` otherwise". On `V(n-2,k-1)` the two agree.

  Dropping the non-singularity condition and replacing equalities by inclusions only weaken the input. The special
  construction for `n = 2k+2` falls under `step`, and the note says it agrees with the general description. Where `E_3`
  is empty in the note (`n = 2k+2`), Lean's `E_3` is merely larger.
* **Nothing in it that the note proves from its own lemmas.** No field asserts disjointness, membership in `V`,
  almost-interlacing, or anything from Lemmas 9.1–9.7 or 9.9. In fact `qg_sub_xg` derives that every label pair
  consists of disjoint vertices; this is the note's remark that Theorem 1.5 re-proves `QG ⊆ SG`. The only statement in
  `KSRec` that the note proves is Lemma 9.8 itself, whose proof (lines 473–477) is a reading of the construction of
  [KS17] (steps (B1)–(B9) and (K1)–(K3), Lemmas 9(i) and 13). Without formalizing simplicial complexes this is the
  natural boundary, and the docstrings say it is not proved here.
* **Consistency.** `KSRec` only bounds `EK` and `EB` from above, and `EK = EB = ∅` satisfies it, so it cannot be
  contradictory. Theorem 1.5 is non-vacuous because the real family also satisfies `hQ` (D).

## D. Theorem 1.5 (`stmt_thm15`, SpecF:52–58; `thm15`, Thm15:24)

`stmt_thm15` says: for all `EK`, `EB` with `KSRec EK EB`, and all `k ≥ 1`, `n ≥ 2k+1`, if
`n-2k+2 ≤ χ(QG EK n k)`, `χ(XG n k) = n-2k+2`, and every edge of `XG n k` is critical (deleting it lowers `χ`), then
`QG EK n k = XG n k`. The cast `((n - 2k + 2 : ℕ) : ℕ∞)` does not truncate, since `n ≥ 2k+1`. `chromaticNumber` is the
Mathlib `ℕ∞`-valued one, and `deleteEdges {s(A,B)}` removes exactly the edge `AB`. `thm15` is the note's argument
(line 492) verbatim. The statement quantifies over every family satisfying `KSRec`, so it is at least as strong as the
statement for the real family.

* **Named inputs versus the note's proof.** The note uses Lemma 9.8, `χ(QG(n,k)) = n-2k+2` [KS17, Theorem 1] (only `≥`
  is needed), and `χ(XG(n,k)) = n-2k+2` together with edge-criticality [KS2, Theorem 1.1]. The Lean statement uses
  exactly these. Of `hX` only `χ(XG) ≤ n-2k+2` is used, and that bound is elementary (N4).
* **Non-vacuity.**
  * For the real family, `KSRec` holds (Lemma 9.8 + [KS17, Lemma 3]) and so does `hQ` [KS17, Theorem 1].
  * `hX` then holds for the Lean `XG`. The lower bound comes from `qg_sub_xg` and `hQ`. The upper bound holds because
    `XG ≤ SG` and `SG(n,k)` has a `(n-2k+2)`-colouring.
  * `hcrit` is [KS2, Theorem 1.1], provided the definition of Section 9 is that of [KS2]. That identification is not
    formalized; see the last bullet and S1.
* **Faithful?** Yes, for the main claim `QG(n,k) = XG(n,k)` and for the adjacency clause (`qg_adj_iff`, Thm15:44).
* **Not formalized.**
  * The construction of `QK` and `QB`: Lemma 9.8 is the input, and the reading of the construction in its proof is
    not checked.
  * [KS17, Theorem 1] and [KS2, Theorem 1.1].
  * The equivalence of the note's control systems and alternators with those of [KS2, Section 3]. The meaning of the
    named inputs `hX` and `hcrit` depends on it.
  * The topological clause, that `XG(n,k)` quadrangulates `RP^{n-2k}`.
  * The clause "`QG(n,k)` is edge-critical". It is immediate from `thm15` and `hcrit`, but it is not stated.

## E. Hygiene

* None of `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `macro`, `syntax`, `elab`, `notation`, `#exit`,
  `unsafe`, `implemented_by`, `extern`, `opaque` or `partial` occurs in the 15 new modules.
* `open Classical in` appears only before `g'` (Rec:59), and `g'` is the only `noncomputable def`.
* The two `Decidable` instances (Basic:44, 49) are for the new predicates `inGap` and `inDC`, by
  `unfold; infer_instance`.
* All imports are plain.
* No docstring cites an internal document, a path or a tool name. The vocabulary is "named input" / "with no named
  input"; none of "unconditional", "premise-free" or "named premise" occurs.
* The docstring points are S1, N2, N3, N5 and N6.

## Findings

### BLOCKING

None.

### SHOULD-FIX

**S1. The docstrings do not say what Theorem 1.5 leaves unformalized, or what the `XG` named inputs mean.**
Locations: `SpecF.lean:5–24` and `SpecF.lean:49–51`, `Thm15.lean:3–11`, `SGCrit.lean:55–62`.

*Problem.* `stmt_thm15` is labelled "Theorem 1.5", and `hX` and `hcrit` are attributed to [KS2, Theorem 1.1]. But they
are statements about `XG n k` as defined from Section 9 of the note. They are [KS2, Theorem 1.1] only through the note's
identification of its alternators with those of [KS2, Section 3], and that identification is not formalized. If it
failed, `hcrit` could be false for this `XG`, and the theorem would be vacuous for the real family. The docstrings also
do not say that the quadrangulation clause is not formalized, or that "`QG(n,k)` is edge-critical" is not stated. The
statements and proofs are fine; only the documented scope is incomplete.

*Fix.* Add one sentence to the `SpecF` module docstring, the `stmt_thm15` docstring and the root docstring, for example:
"`XG n k` is defined from Section 9 of the note, which identifies it with the graph of [KS2]. That identification is
not formalized, and the named inputs on `XG n k` are [KS2, Theorem 1.1] read through it. The statement that `XG(n,k)`
quadrangulates `RP^{n-2k}` is not formalized." Optionally add a one-line corollary `qg_critical` (every edge of
`QG EK n k` is critical, by rewriting with `thm15` and using `hcrit`).

### NIT

**N1. Linter warning (`Rec.lean:48:26`).** The binder `hk : 1 ≤ k` of `I_pair` is unused. It is the only message in the
build. Fix: drop the binder and the argument at the two call sites (Rec:347 and Rec:349), or rename it `_hk`.

**N2. Module docstrings describe declarations that live in the next file.**
* `Base.lean:9–10` lists `I k j` and `I_pair`, which are in `Rec.lean:17–57`.
* `L2b.lean:8–10` cites `L2_case3A` and `L2_case3B`, which are in `L2c.lean`.
* `L3.lean:6–8` cites `L3`, `L3_case1` and `cor_L3`, which are in `L3b.lean`.
* `L4b.lean:6–10` cites `L4`, `L4_x1` and `L4_noone`, which are in `L4c.lean`.

Fix: delete these items, or write "(in `SGCrit.QGXG.…`)".

**N3. The `disj` docstring (`Rec.lean:104–106`) states the extra hypotheses but not why.** Fix: add "The note assumes
only that the pairs in `EB(n-2,k-1)` are disjoint; its proof uses that labels are vertices, which holds by the
construction. Here this is a hypothesis, and only its vertex part is used for `EK(n-3,k-1)`."

**N4. `hX` is stronger than needed (`SpecF.lean:55`, used at `Thm15.lean:39`).** Only `χ(XG n k) ≤ n-2k+2` is used. That
bound is elementary: colour `A` by `min (min A) (n-2k+2)`. Optional: weaken `hX` to `≤`, or prove it and drop it. That
would leave `KSRec`, `hQ` and `hcrit` as the only named inputs.

**N5. The version text in the root docstring is incomplete (`SGCrit.lean:31–41`, 55).** No sentence says which record
version accompanies version 5 of the note. Version 5 adds Section 9 and moves the remarks, including the `SG(12,4)`
example cited at line 33, to Section 10. "Section 9" now names different things for versions 4 and 5. Fix: add one
sentence.

**N6. The `KSRec` docstring (`Rec.lean:63–66`, field docstring 73–74) and the `g'` docstring (`Rec.lean:60`) use
`V_0(m,k) = V(m-1,k)` without citing it.** Fix: cite [KS17, Lemma 3] as part of what the named input encodes.

**N7. Process.** The development build wrote its oleans to a persistent object directory, and it did not rebuild the unchanged
modules imported by `SGCrit.lean` and the axiom check. The QGXG chain was rebuilt and depends only on Mathlib, so the
results above stand. Before freezing, run one clean full build.

## Verdict: SOUND WITH FIXES

Counts: **BLOCKING 0**, **SHOULD-FIX 1**, **NIT 7**.

The definitions match Section 9 of the note. Lemmas 9.1–9.7 are formalized faithfully. Lemma 9.9 carries two extra
hypotheses, which are implicit in the note and discharged in the induction. `KSRec` is a weakening of Lemma 9.8, valid
given [KS17, Lemma 3], and it contains nothing that the note derives from its own lemmas. `stmt_thm15` states the main
claim of Theorem 1.5, using exactly the external results that the note's proof uses. The fixes concern only
documentation (S1, N2, N3, N5, N6), one linter warning (N1), one optional weakening of a named input (N4) and one
process step (N7). No statement or proof needs to change.
