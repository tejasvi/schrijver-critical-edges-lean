# Response to audit 9A

Verdict of the audit: sound with fixes, no blocking finding. All findings concern the documentation; no statement and no proof was changed. One lemma was added
(N3) and two unused lemmas were removed (N4).

- **S1 (credit).** Done. The documentation of `Low/Bound.lean` and the README now say that the bound is part of [KS2, Theorem 1.1], that [KS2, Section 4] deduces it from
  Stiebitz's theorem on generalised Mycielski graphs, and that Müller and Stehlík gave a discrete proof of Stiebitz's theorem with the version of Fan's lemma by Prescott
  and Su, for triangulated spheres that are built up from hemispheres. I compared this with the paper of Müller and Stehlík (arXiv:1710.01072v1, pages 1 to 4): their
  Theorem 2.1 is the version of Prescott and Su, for triangulations aligned with hemispheres, and the proof of their Corollary 3.1 changes the signs by `(-1)^{|λ(v)|}`, as the
  proof here does by `(-1)^{c(x)}`. The text therefore says that the method is the same. `SpecK.lean` has one sentence with a pointer.
- **S2 (complexes).** Done. The text now says that the chains follow the recursion of the complexes of [KS17], but that the collar is subdivided in another order, so that
  their simplices need not be faces of these complexes.
- **S3 (README numbers).** Done: version 7 of the note, 119 declarations.
- **S4 (version 7 of the note).** Done. The README names Section 10, Theorem 1.6 and Corollary 1.7 as not formalized, in the summary and in the list "Not formalised". The remarks
  are cited as Section 11 and the conjecture as Conjecture 11.1. `SpecI.lean` and the root module give both section numbers for the example in `SG(12,4)`.
- **N1.** Done (`be_gw`).
- **N2.** Done: the header of `Low/Rec.lean` gives the ranges of `k` and the chains for `k = 0`.
- **N3.** Done: `gw_eq : gw m k P = g' (m + 3) k P`.
- **N4.** Done: `al_def` and `HF_succ_zero` removed.
- **N5.** Done: `CritAll.lean` and the README name `xg_not_colorable`, and `Low.not_colorable` for `n ≥ 2k + 1`.
- **N6.** Done: the root module names the two colourings.
- **N7.** Done: the titles of `SpecK.lean` and `CritAll.lean` now speak of the consequences for `QG(n,k)` and do not say "with no named input".
- **N8, N9.** Done as suggested.
- **N10.** Not changed: `1 ≤ k` is kept, as in [KS2] and in the other statements.
- **N11.** The documentation of `SpecK.lean` now says what "critical" means: deleting the edge decreases the chromatic number. This is the meaning in the note. The statement that no
  vertex is isolated was not added.
