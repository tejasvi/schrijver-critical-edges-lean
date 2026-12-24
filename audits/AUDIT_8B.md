# Audit 8B: Theorem 1.5 from the recursion alone (Part B)

Reviewer: independent, fresh context. Date: 2026-12-24 (UTC).

## Verdict

**SOUND WITH FIXES** (documentation only).

There are no blocking findings. Every inclusion in `KSRecInv` holds in the construction of [KS17, Section 4], for all `n`, `k` in
its stated range, including `k = 1`, `n = 2k+2` and the relabelling of step (B9). I give a general argument for each field, and I
confirmed the fields on the complexes themselves in 35 cases `(n,k)`. `KSRecEq` is satisfiable, by `labK`, `labB`, and it determines
`EK(n,k)` completely. The induction `xg_sub_qg` and the lemmas of `Conv.lean` are correct on paper. No statement has a hidden
hypothesis or is vacuous.

Three passages of text should be corrected. The text attributes the opposite inclusions of part (2) to Lemma 9.8 of the note, which
does not state them (S1). The reason given for them is wrong as worded for step (B4) and leaves out the special cases (S2). The root
module says that Theorem 1.5 is proved without [KS2, Theorem 1.1], but this is true only of the equality (S3).

## Scope and method

What I read: the new files `QGXG/Conv.lean`, `QGXG/ConvRec.lean`, `QGXG/Lab.lean`, `SpecH.lean`, `QGXG/Thm15Rec.lean`; the changes in
`SpecF.lean`, `SpecG.lean` and the root module `SGCrit.lean` against the previous version; the definitions in `QGXG/Basic.lean`,
`Move.lean`, `L4a.lean`, `Rec.lean`, `KS2.lean` and the files `Thm15.lean`, `Thm15KS2.lean`; [KS17, Sections 2–5]; Section 9 and
Theorem 1.5 of the note; the definitions in [KS2, Sections 1–3].

Independent computations, with small programs written for this audit:

* **The construction itself.** The complexes `QK(n,k)` and `QB^black(n,k)` were built from the steps of [KS17, Section 4]: cloning on
  the interior boundary, contraction, the two special cases, fill-in, relabelling, gluing. Cases: `k=1`, `n=3..9`; `k=2`, `n=5..11`;
  `k=3`, `n=7..11`; `k=4`, `n=9..13`; `k=5`, `n=11..14`; `k=6`, `n=13..16`; `k=7`, `n=15..17`.
* **The recursion.** A literal transcription of `lab` was compared with `XG(n,k)`, computed both from the note's definition and from
  the definition of [KS2], for all 49 pairs with `k ≥ 1`, `2k+1 ≤ n ≤ 15`.
* **The lemmas of `Conv.lean`.** Each statement was tested for every almost-interlacing pair and every alternator, for `k=1, n≤8`;
  `k=2, n≤12`; `k=3, n≤13`; `k=4, n≤14`; `k=5, n≤15`.
* **The hypothesis of `stmt_critical_rec`.** Criticality of all edges of `XG(n,k)` was checked for `(3,1)`, `(4,1)`, `(5,1)`, `(5,2)`,
  `(6,2)`, `(7,2)`, `(8,2)`, `(7,3)`, `(8,3)`, `(9,3)`, `(9,4)`, `(10,4)`. A run for `(11,4)` did not finish in the time allowed.

What I did not do: I did not run Lean or check compilation or the axiom lists. I did not re-audit the proofs of Lemmas 9.4–9.7 or
[KS2, Theorem 1.1].

## Findings

### Blocking

None.

### Should fix

**S1. The opposite inclusions of part (2) are attributed to Lemma 9.8 of the note, which does not state them.**
Places: `SGCrit/QGXG/ConvRec.lean:7-8, 124-125, 137, 139, 141`; `SGCrit/SpecH.lean:7-9, 11-12, 24-26`; `SGCrit/SpecF.lean:30-31`;
`SGCrit/SpecG.lean:18-19`; `SGCrit.lean:85`.

* Lemma 9.8 of the note states parts (1) and (3) as equalities, but part (2) only as `EB(n,k) ⊆ E_1 ∪ E_2 ∪ E_3 ∪ E_4`. Its proof
  shows only this direction. So `base`, `one_old`, `one_new` and `swap` are in the note, and `old`, `clone` and `fill` are not.
* The text says "the recursion of Lemma 9.8 with its inclusions in both directions". The docstrings of the three fields read
  "Lemma 9.8(2): `E_1 = EK(n-1,k) ⊆ EB(n,k)`", "Lemma 9.8(2): `E_2 ⊆ EB(n,k)`", "Lemma 9.8(2): `E_4 ⊆ EB(n,k)`".
* A reader who trusts Lemma 9.8 as printed therefore does not get `KSRecEq` from it. The named input of `thm15_rec` is stronger than
  the named input `KSRec` of `thm15`, and `SpecG.lean:18-19` ("states the same equality without the named inputs ...") does not say so.

Suggested fix. In `SpecH.lean:11`: "`KSRecEq EK EB`: `KSRec` (the inclusions of Lemma 9.8) together with `KSRecInv` (the opposite
inclusions). The note states parts (1) and (3) of Lemma 9.8 as equalities, but part (2) only as `EB(n,k) ⊆ E_1 ∪ E_2 ∪ E_3 ∪ E_4`.
The inclusions `E_1, E_2, E_4 ⊆ EB(n,k)` are read off from the same steps of [KS17] and are not stated in the note." In the three
field docstrings, replace "Lemma 9.8(2):" by "Opposite to Lemma 9.8(2), not stated in the note:". In `SpecF`, `SpecG` and the root,
replace "with its inclusions in both directions" by "with the opposite inclusions added (`KSRecEq`, stronger than Lemma 9.8 as stated
in the note)". A later version of the note could state part (2) as an equality: by the answers to B1 and B2 below,
`EB(n,k) = E_1 ∪ E_2 ∪ E_4`, and `E_3 ⊆ E_4`.

**S2. `SGCrit/QGXG/ConvRec.lean:125-128`: the reason given for the inclusions is not correct as worded, and the special cases are
missing.** The docstring says "cloning and contraction keep all neighbours (steps (B1)–(B5))".

* By [KS17, Section 2] a clone `v*` receives only the neighbours of `v` on the current interior boundary. In step (B4) this matters.
  The original black vertices have then left the interior boundary [KS17, Lemma 9(i)], so the clone of a white `Z` is not adjacent to
  the original black neighbours of `Z`.
* Example, `n = 7`, `k = 2`: black `{3,6}` and white `{1,4}` are adjacent in `QK(6,2)`. The clone of white `{1,4}` is contracted into
  white `{4,6}`, which is not adjacent to black `{3,6}` (the two sets meet).
* The field `clone` is still true, because it concerns only black clones. The reason is the order of the steps: all black vertices
  are cloned in (B1)–(B2), while every white vertex is still on the interior boundary.
* Steps (B1)–(B5) are not used for `k = 1` and `n = 2k+2`. The fields cover these cases, and the docstring does not mention them.

This docstring is the only place where the named input is justified, so it should be exact. Suggested text:

> They hold in the construction of [KS17, Section 4]. `base`: `QK(2k+1,k)` is the circuit through all `I_j`. `one_old`, `one_new`: for
> `k = 1` the ball is the cone over `QK(n-1,1)` with apex `{n}`. `old`: no step removes an edge of `QK(n-1,k)`; cloning only adds
> faces, (B3) contracts edges between new vertices, and (B5) contracts a new vertex into an old one, which keeps its label. `clone`:
> (B1)–(B2) clone every black vertex of `QK(n-1,k)` while all white vertices are still on the interior boundary, so the clone of `C`
> is adjacent to all white neighbours of `C`, and the contractions keep them. For `n = 2k+2` the clones of `I_3, …, I_{2k+1}` and the
> two joins give the same edges, as `cl(I_1,n) = cl(I_3,n)` and `cl(I_2,n) = cl(I_{2k+1},n)`. `fill`: (B6)–(B9) add the whole
> colour-reversed ball `QB^white(n-2,k-1)`, relabelled by `g_n` (black) and `g'` (white). `swap`: (K1)–(K3).

**S3. `SGCrit.lean:84-85` (also `SGCrit/SpecF.lean:30-31`, `SGCrit/SpecH.lean:7-17`, `SGCrit/QGXG/Lab.lean:9-10`): what is proved of
Theorem 1.5 is overstated.** The root says "It also proves Theorem 1.5 without [KS17, Theorem 1] and [KS2, Theorem 1.1]". Theorem 1.5
of the note has a second sentence: `QG(n,k)` is edge-critical, and `XG(n,k)` is a quadrangulation of `RP^{n-2k}`.

* Only the equality (and with it the description of adjacency) is proved without these two results.
* Edge-criticality still needs [KS2, Theorem 1.1]. It is a hypothesis of `stmt_critical_rec`, which the root does not mention.
* The quadrangulation statement is not formalized. In the note it uses [KS17, Theorem 1]. The root (lines 70-71) and `SpecF.lean:27-28`
  say that it is not formalized; `SpecH.lean`, the statement file for version 8, does not.

Suggested fix for the root: "It also proves the equality `QG(n,k) = XG(n,k)` of Theorem 1.5 without [KS17, Theorem 1] and [KS2,
Theorem 1.1] … That every edge of `QG(n,k)` is critical still uses [KS2, Theorem 1.1] (`SGCrit.QGXG.critical_rec`), and the
quadrangulation statement is not formalized." The last sentence should also be added to the header of `SpecH.lean`. In `SpecF.lean:30`,
replace "Theorem 1.5" by "the equality of Theorem 1.5".

### Nits

**N1.** `Conv.lean:8, 10-11, 516` and `ConvRec.lean:147, 204` say "vertices of `C_{n-1}`" (or `C_{n-3}`) for sets `A`, `B`. The vertices
of `C_{n-1}` are the numbers `1, …, n-1`. Write "vertices of `SG(n-1,k)`" and "vertices of `SG(n-3,k-1)`".

**N2.** `ConvRec.lean:7-10, 124-125`: "as far as they are needed" does not say what is left out. Add: "there is no field for `E_3`; under
`KSRecEq` one has `E_3 ⊆ E_4`" (see the answer to question B2).

**N3.** `Lab.lean:7-8`: "the pairs obtained are the almost-interlacing ones in either case" is exact for `EK(n,k)` with `k ≥ 1`,
`n ≥ 2k+1`. The set `EB(n,k)` consists only of those with `n ∈ A` or with both sets in `V(n-1,k)`; it too is the same in either case.
Add "of `EK(n,k)`".

**N4.** `Lab.lean:6`: "`lab n k = (EK(n,k), EB(n,k))`" uses the note's names for the label sets of [KS17]. Add half a sentence: "that these
are the label sets of the complexes of [KS17] is what the named input says, and is not proved". The values for `n ≤ 2k`, and
`EB(2k+1,k)`, have no meaning and are not used.

**N5.** `SpecH.lean:11-12`: "It is the only named input" is not true of the last statement of the list, `stmt_critical_rec`, as line 17
says. Write "the only named input of the statements below, except the last". The headers "Section 9: …" of `Conv.lean`, `ConvRec.lean`
and `Lab.lean` could say that this induction is not in the note.

## Answers to the questions

### Question B1: do the inclusions of `KSRecInv` hold in the construction?

**Yes, all seven fields, for all `n`, `k` in their stated ranges.** Three facts from [KS17] are used.

* (F1) Cloning a vertex `v` of the interior boundary adds the faces `σ ∪ {v*}` for the faces `σ ∋ v` of the interior boundary, and
  removes nothing. On the interior boundary `v*` replaces `v`, and all other vertices stay there.
* (F2) Contracting an edge `uv` gives a vertex adjacent to all neighbours of `u` and of `v`. Other adjacencies do not change.
* (F3) The antipodal map exchanges the colours and keeps the labels. So `QB^white(m,l)` is the colour-reversed copy of
  `QB^black(m,l)`: black `X` and white `Y` are adjacent in it exactly when `(Y,X) ∈ EB(m,l)`.

| Field | Steps | Holds | Reason |
|---|---|---|---|
| `base` | circuit `QK(2k+1,k)` | yes, equality | The circuit passes twice through `I_1, I_2, …, I_{2k+1}`, with the colours exchanged the second time. So both ordered pairs occur for every `j`, with `I_{2k+2} = I_1`. |
| `one_old`, `one_new` | special case `k = 1` | yes, equality | The ball is the cone over `QK(n-1,1)` with apex black `{n}`. For `n = 4` the special construction for `n = 2k+2` gives the same complex. |
| `old` | (B1)–(B5), (B9) | yes | (B1), (B2), (B4) add faces only. (B3) contracts edges between two new vertices. (B5) contracts a new white vertex into the old white vertex `cl(Z,n-1)`, which keeps its label and its neighbours. (B9) keeps the labels of this part. For `n = 2k+2`, clones and joins are only added. |
| `clone` | (B1)–(B3) | yes | See below. |
| `fill` | (B6)–(B9) | yes | See below. |
| `swap` | (K1)–(K3) | yes | `QK(n,k)` is the ball together with its antipodal copy. By (F3), `(A,B) ∈ EB(n,k)` gives `(A,B)` in one half and `(B,A)` in the other. |

**`clone`, `n > 2k+2`.** Let `(C,B) ∈ EK(n-1,k)`.

1. At the start the interior boundary is all of `QK(n-1,k)`. Step (B1) clones the black vertices with label in `V_+(n-1,k)`, and (B2)
   those with label in `V_0(n-1,k)`. The singular ones are included; only (B4) has a non-singularity condition. So every black vertex
   is cloned exactly once.
2. During (B1)–(B2) only black vertices are cloned and nothing is contracted. By (F1), when it is the turn of black `C`, this vertex
   and all white vertices are still on the interior boundary, and so is the edge from black `C` to white `B`. So the clone of `C` is
   adjacent to white `B`. The order of cloning does not matter.
3. If `C ∈ V_+(n-1,k)`, the clone has the label `cl(C,n)`. If `C ∈ V_0(n-1,k)`, step (B3) contracts the temporary clone with the vertex
   labelled `cl(cl(C,n-1),n) = cl(C,n)` [KS17, Lemma 4], and by (F2) the result is adjacent to white `B`.
4. Steps (B4)–(B5) remove no edge, and white `B` keeps its label.

**`clone`, `n = 2k+2`.** For `3 ≤ j ≤ 2k+1` black `I_j` is cloned as above. The two remaining vertices are covered by the joins:

* `cl(I_1,n) = {3,5,…,2k-1,n} = cl(I_3,n)`. The white neighbours of black `I_1` are `I_{2k+1}` and `I_2`. The join of the clone of `I_3`
  with the path white `I_{2k+1}`, black `I_1`, white `I_2` contains both edges.
* `cl(I_2,n) = {2,4,…,2k-2,n} = cl(I_{2k+1},n)`. The white neighbours of black `I_2` are `I_1` and `I_3`. The join of the clone of
  `I_{2k+1}` with the path white `I_1`, black `I_2`, white `I_3` contains both edges.

**`fill`.** By (B7)–(B8) the whole ball `QB^white(n-2,k-1)` is added. For `(P,Q) ∈ EB(n-2,k-1)` it has, by (F3), the edge from black `Q` to
white `P`. Step (B9) relabels black `Q` as `g_n(Q)`. It relabels white `P` as `g_n(P)` if `P ∈ V_+(n-2,k-1)` and as `g_{n-1}(P)`
otherwise. As `V_0(n-2,k-1) = V(n-3,k-1)` [KS17, Lemma 3], this is `g'` as defined in `Rec.lean:62`. On the common boundary the rule returns
the old labels, since `g_n(f(cl(A,n))) = cl(A,n)` and `g_{n-1}(f(A)) = A` for `A ∈ V_+(n-1,k)`. So the pair `(g_n(Q), g'(P))` lies in
`EB(n,k)`, in this order. The argument includes `k-1 = 1` (the cone) and `n = 2k+2`.

As for `KSRec`, all this assumes that the construction can be carried out, that is, [KS17, Lemma 10]. In every case computed the interior boundary had the vertex set of Lemma 10(i), contained every edge
between two of its vertices (as Lemma 10(ii) says), and was mapped by `f` onto `QK(n-3,k-1)` (Lemma 10(iii)).

**Check on the complexes.** In all 35 cases:

* every field of `KSRecInv` and of `KSRec` holds, with `EK`, `EB` read off from the complexes;
* whenever a black vertex is cloned (in (B1)–(B2), and for `n = 2k+2`), the white neighbours of the clone are exactly those of the
  original vertex in `QK(n-1,k)`;
* the black-white edges of the fill-in (`k ≥ 2`, `n ≥ 2k+2`) are exactly `E_4`;
* `EK(n,k)` is the set of almost-interlacing pairs, and `EK`, `EB` agree with `lab`;
* the complex is a closed pseudomanifold with no monochromatic facet and no antipodal pair in a face. Its Euler characteristic is that
  of the sphere (computed in all cases but `(11,2)`).

Reversing the orders of cloning (12 cases) changes some faces but no black-white edge.

### Question B2: `KSRecEq` and `lab`

* **Satisfiable: yes**, by `labK`, `labB`. For `n ≥ 2` one step of `lab` is exactly `stepEB` followed by `stepEK`, and each field is one
  clause of these.
* **`lab` is the recursion of Lemma 9.8 with equality**, and with `E_3` for all `Z ∈ V(n-2,k) = V_0(n-1,k)`. For `n ≥ 2k+2` the definition
  uses only `EK(n-1,k)` with `n-1 ≥ 2k+1` and `EB(n-2,k-1)` with `n-2 ≥ 2(k-1)+2`. For `n = 2k+1` it uses only the base pairs. So the
  meaningless values at small `n` are never used.
* **`KSRecEq` is neither vacuous nor weak.** By `qg_sub_xg` and `xg_sub_qg`, every solution has `EK(n,k)` equal to the set of all
  almost-interlacing pairs, for `k ≥ 1` and `n ≥ 2k+1`.
* **The non-singularity condition makes no difference.** An `E_3` pair is almost-interlacing (Corollary 9.6), with `n` in the first set
  and `n-1` in the second. For such pairs the induction uses only `fill`, so `E_3 ⊆ E_4`. The computation confirms this, and gives the
  same `EK` and `EB` with the condition, without it, and with `E_3` left out.
* **The text about `stmt_thm15_lab` is honest.** `SpecH.lean:16, 43`, `Lab.lean:9`, `Thm15Rec.lean:8-9` and the root (lines 87-88) all say that
  the statement is about the graph defined in Lean by the recursion. N4 suggests one more half-sentence.

### Question B3: the induction and `Conv.lean`

All correct. The cases on paper, for `(A,B)` almost-interlacing in `C_n` with alternator `P`:

1. **Both sets in `V(n-1,k)`** (`almostInter_pred`). By Lemma 9.2 each `[d_i,n]` meets `A`, so `d_i ≤ n-1`. The other conditions do not
   depend on `n`, so `P` is an alternator in `C_{n-1}`. The induction gives `EK(n-1,k)`, then `old` (or `one_old`).
2. **`n ∈ A`, `n-1 ∉ B`** (`clone_inv`).
   * `1` and `n-1` are not in `A`. By Lemma 9.2 each `[d_i,n]` meets `B ⊆ [1,n-2]`, so `n-1` is not in the alternator.
   * If `n-2 ∈ A`, then `n-2` and `n` are consecutive elements of `A ∪ B` in the same set with no alternator element between them,
     against Lemma 9.1. So `C = (A∖{n}) ∪ {n-1}` is in `V(n-1,k)`.
   * Moving `n` to `n-1` keeps the cyclic order, the gaps up to elements outside the alternator, and (C4). So `P` is an alternator of
     `(C,B)` in `C_{n-1}`. As `1 ∉ C` and `max C = n-1`, `cl(C,n) = A`. Then `clone` applies.
3. **`n ∈ A`, `n-1 ∈ B`** (`fill_inv`). Put `Q = (A∖{n})-1` and `P' = (B∖{y})-1`, with `y = 1` if `1 ∈ B` and `y = n-1` otherwise.
   * All `d_i ≤ n-2`. A pair with `c = 1` occurs only for `y = n-1`, and then `[d_1,n] ∩ (A ∪ B) = {n-1,n}`. After removing it, every
     interval contains `n` and `y`, so the system shifted by one satisfies (C1)–(C4) for `(P',Q)` in `C_{n-2}`.
   * Only the gap through `n` and `1` needs a parity check. I checked `y = 1`, `y = n-1` without a pair `c = 1`, and `y = n-1` with
     one: Lemma 9.1 holds in each.
   * If `1 ∈ B`, then `n-2 ∈ P'` and `g'(P') = g_n(P') = B`. If `1 ∉ B`, then `P' ∈ V(n-3,k-1)` and `g'(P') = g_{n-1}(P') = B`. Also
     `Q ∈ V(n-3,k-1)`, because `2` and `n-2` are not both in `A` (`not_two`: otherwise Lemma 9.1 for the gap `(n,2)` gives `c_1 = 1`, and
     then `[d_1,n]` contains `n-2` and `n`, against (C4)). In both cases `g_n(Q) = A`.
   * So the induction hypothesis for `(n-2,k-1)` applies to `(P',Q)`, and then `fill`.

If neither set contains `n`, both are in `V(n-1,k)` (`top_mem`): if `1, n-1 ∈ A`, then Lemma 9.1 for the gap `(n-1,1)` gives `d_1 = n`,
but `[n,n] ∩ A` is empty, against Lemma 9.2. The case `n ∈ B` follows by symmetry and the second half of `swap`. The base case is
`base_inv`: exactly one element is missing from `A ∪ B`, and the others alternate. The ranges needed for the induction hypotheses hold
in each case.

### Question B4: the statements and Theorem 1.5

`stmt_thm15_rec`, `stmt_thm15_ks2_rec` and `stmt_critical_rec` say what their own docstrings say, for all `k ≥ 1`, `n ≥ 2k+1`. The
hypothesis of `stmt_critical_rec` is [KS2, Theorem 1.1] (edge-criticality) for the given `(n,k)`. It was true in the 12 cases checked, so
the statement is not vacuous there.

| Claim of Theorem 1.5 | Formalized | Named inputs | Does the text say so? |
|---|---|---|---|
| `QG(n,k) = XG(n,k)` | `thm15_rec`, `thm15_ks2_rec` | `KSRecEq` | yes, but see S1 |
| adjacent exactly when almost-interlacing | same, by the definition of `XG` | `KSRecEq` | yes |
| `QG(n,k)` is edge-critical | `critical_rec` | `KSRecEq` and [KS2, Theorem 1.1] | in `SpecH`; not in the root (S3) |
| `XG(n,k)` is a quadrangulation of `RP^{n-2k}` | no | – | in the root and `SpecF`; not in `SpecH` (S3) |

So Theorem 1.5 of the note claims more than is formalized, and the text says so only in part.

### Question B5: the text

Inaccurate or unclear: S1–S3 and N1–N5. I checked the rest of the text of the new files, the changes in `SpecF.lean` and `SpecG.lean`, and the
part of the version 8 paragraph of the root about Theorem 1.5, and found it accurate. This includes the lemma numbers of the note (9.1–9.9),
the theorem numbers of [KS17] and [KS2], the step names of [KS17], the description of the alternators in the header of `Conv.lean`, and the
description of how the note proves Theorem 1.5.

## Follow-up

Date: 2026-12-24 (UTC). I checked the corrected Lean files, the response, and the README text on Theorem 1.5.

**Result: all eight findings are resolved in the Lean files. One phrase in the README still has to be corrected (F1); F2–F4 are
optional.**

| Finding | Result |
|---|---|
| S1 | Resolved. `ConvRec.lean` (docstring of `KSRecInv` and the fields `old`, `clone`, `fill`), `SpecH`, `SpecF`, `SpecG` and the root say that the opposite inclusions are added to Lemma 9.8, or that the note does not state them. See F1 for the README and F4 for one header line. |
| S2 | Resolved. The reason is now given field by field, with the order of the cloning steps and the cases `k = 1` and `n = 2k+2`. I compared each sentence with the steps of [KS17, Section 4]; all are correct. |
| S3 | Resolved. The root, `SpecH`, `SpecF`, `Thm15Rec` and `Lab` speak of the equality. The root and `SpecH` say that criticality uses [KS2, Theorem 1.1] and that the quadrangulation is not formalized. |
| N1 | Resolved in all five places. |
| N2 | Resolved (header of `ConvRec.lean`). |
| N3, N4 | Resolved (header of `Lab.lean`). |
| N5 | Resolved (`SpecH.lean:14`; `Conv.lean:20-21`, `ConvRec.lean:4` and the root for the induction). |

**Changes to the code.** With comments removed, all Lean files are the same as in the first review, except for `base_eq` in `ConvRec.lean`.
Its hypothesis `1 ≤ k` was removed, together with its two uses in `base_inv`. This is correct. No step of the proof needs it, and for
`k = 0` the lemma is empty, since `X = ∅`. `base_inv` still has `1 ≤ k`, which it needs for `after k w 1 ≠ w`. The statements of
`SpecH.lean` and the structures `KSRec`, `KSRecInv`, `KSRecEq` are unchanged. The README is right that the Lean files of version 7 are
unchanged except for the root module, the axiom check and the documentation of the nine statement files that it lists.

**The README.** The section "Theorem 1.5 (version 8)", the part on the converse inclusion and the paragraph "Not formalised" are accurate,
except for the following.

* **F1 (should fix).** Paragraph "Not formalised": "in Section 9, Lemma 9.8 (the named input `KSRecEq`)". This is the attribution of S1
  again: `KSRecEq` is more than Lemma 9.8. Suggested text: "in Section 9, Lemma 9.8 and the opposite inclusions added to it (the named
  input `KSRecEq`; only Lemma 9.8, `KSRec`, in the forms of versions 6 and 7)".
* **F2 (optional).** Section "Theorem 1.5 (version 8)", first item: "every black vertex is cloned" is not literally true for `k = 1` (a cone)
  and `n = 2k+2` (`I_1` and `I_2` are not cloned). Add "apart from the special cases `k = 1` and `n = 2k + 2`".
* **F3 (optional).** The part on the converse inclusion lists three cases of the induction. The case `n ∈ B` is missing. Add: "the case
  `n ∈ B` follows by symmetry, with part (3); for `n = 2k + 1` and `k = 1` part (1) is used".

**One header line.** **F4 (optional).** `ConvRec.lean:7` still says "the inclusions of the recursion of Lemma 9.8 opposite to those of
`KSRec`". The docstring of `KSRecInv` makes the point clear. Deleting "of the recursion of Lemma 9.8" would make the header agree with it.

**Not confirmed.** The response says that the whole library was built again after these changes. I did not check compilation, and the build
records that I could see were older than the changes.
