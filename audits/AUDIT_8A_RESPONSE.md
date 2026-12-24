# Response to audit 8A (the lower bounds with no named input)

All findings are accepted. The fixes concern documentation only; no statement and no proof was changed.

- S1. The root module now says that the equality `QG(n,k) = XG(n,k)` of Theorem 1.5 is proved without [KS17, Theorem 1] and [KS2, Theorem 1.1],
  that the named input is the recursion of Lemma 9.8 with the opposite inclusions added, that the note states part (2) of the lemma only as an
  inclusion, that edge-criticality still uses [KS2, Theorem 1.1], and that the quadrangulation is not formalized. `SpecF` and `SpecH` were changed
  in the same way (see also the response to the second audit).
- N1. The documentation of `cnt_eq_one` now speaks of the chains on the first `m` coordinates with the signs `+, -, +, …`; that of `flip` says step
  `M`.
- N2. The root module now says that version 8 proves, with no named input, the results that versions 4 to 7 of the record derive from the Borsuk graph
  bound.
- N3. The version ranges in `SpecI`, `Spec` and `Spec4` were corrected: named inputs in versions 1 to 3, derived from the Borsuk graph bound in
  versions 4 to 7, proved in version 8; `premise_LS` is described as a hypothesis of the relative statements.
- N4. `SpecI` says that its statements are proved in `SGCrit.Fan.Thms`, from the lower bound `not_colorable`; the header of `Thms.lean` describes how
  each group of statements is obtained.
- N5. `SpecI` says that Schrijver's vertex-criticality is not stated.
- N6. `Spec3`, `Spec5`, `SpecC` and `SpecD` point to `SGCrit.SpecI`.
- N7. The words "slightly generalises" were removed from `Spec2` and `Spec5`; the files only say what the statements allow.
- N8. The documentation of `stmt_lemmaC_all` says what `x`, `V'` and `W'` are.
- N9. Full references for Fan, Matoušek and Ziegler were added after checking them. The labelling used in `Bound.lean` is that of the combinatorial
  proof of Schrijver's theorem by F. Meunier (J. Combin. Theory Ser. A 118 (2011) 1820–1828, Section 4 of arXiv:0912.4748), with the largest colour in
  place of the smallest; this is now said there and in the README.

After these changes the whole library was built again from an empty object directory.

## After the follow-up

- F1. Corrected in the README: of two vertices of colour `0` the argument uses only that they are not the two ends of an interlacing edge.
- F2. Checked in Section 4 of arXiv:0912.4748: there the sign below `2k` blocks is that of the first nonzero entry, the colour is the smallest, and
  the proof uses Tucker's lemma. `Bound.lean` and the README now say "with the last sign in place of the first and the largest colour in place of the
  smallest", and that the proof here uses the parity lemma.
- F3, F4. The README was changed as suggested.
- F5. The line breaks in `SpecI` and in the README were corrected.

The final build recorded in `build_final/` was made after all these changes.
