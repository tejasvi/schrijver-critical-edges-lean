# Response to audit 7A (the definitions of [KS2] and their identification with Section 9)

Verdict of the review: SOUND WITH FIXES (no blocking finding, one should-fix, nine nits). All findings are addressed
in the Lean tree of version 7; development build 4 (2026-12-24 02:40Z) recompiled every changed
module with no output except the axiom check (73 lines, each within `propext`, `Classical.choice`, `Quot.sound`).

- **S1** (docstring of `stmt_thm15_ks2` overstated which named inputs are stated in their sources' definitions): fixed.
  It now says that the named input [KS2, Theorem 1.1] is stated in the definitions of [KS2], that the [KS17] input is
  about the graph `QG EK n k` of the label family, and that `KSRec` and the [KS17] input are stated through the note's
  reading of the construction of [KS17], as in `SGCrit.SpecF`.
- **N1** (module docstring of `KS2.lean`): fixed as suggested. The differences are now attributed to the
  formalization of Section 9 in `SGCrit/QGXG/Basic.lean` (pairs `(c_i, d_i)`, `inDC` for `[d_i, c_i]`, (C1) as
  `c_i + 1 ≤ k`, `SwIn`, cyclic `AltOK` as in the note).
- **N2** (`Interlacing` docstring exact only for disjoint sets): the docstring now says "for disjoint `A`, `B`, as in
  [KS2]". The definition is unchanged; it is only applied to the switched pair of a disjoint pair.
- **N3** (pointers named the statement `stmt_xg_eq`, and `thm15_ks2` as part of the identification): `SpecF.lean`
  (two places) and `Thm15.lean` now name `SGCrit.QGXG.KS2.almostInter_iff` and `SGCrit.QGXG.xg_eq` for the
  identification and `thm15_ks2` for the theorem that uses it.
- **N4** (pairs conflated with alternators): the phrase is now "which identifies its alternators with those of
  [KS2, Section 3], and so its almost-interlacing pairs with those of [KS2]" in `SpecF.lean` (two places),
  `Thm15.lean` and `SGCrit.lean`.
- **N5** (formatting): the edited paragraphs are reflowed; no line of the new or changed files exceeds 120 characters.
- **N6** (root docstring): now "The statements are in `SGCrit.SpecF` and `SGCrit.SpecG`".
- **N7** (only development builds): a clean full build on a fresh olean root precedes any freeze of record version 7
  (as for version 6), with the regenerated checksums.
- **N8** (optional corollaries): `qg_adj_iff_ks2` (adjacency in `QG(n,k)` is almost-interlacing in the sense of [KS2])
  and `qg_critical_ks2` (every edge of `QG(n,k)` is critical), both under the hypotheses of `stmt_thm15_ks2`, are added
  in `SGCrit/QGXG/Thm15KS2.lean` and to the axiom check (73 lines). The non-vacuity lemma is not added (not needed, as
  the review notes).
- **N9** (duplicated block): the two `hfilt` blocks of `almostInter_iff` now use one lemma, `KS2.filter_inDC`.
