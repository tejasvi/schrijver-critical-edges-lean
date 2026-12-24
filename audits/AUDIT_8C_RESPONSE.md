# Response to audit 8C (the colouring of XG(n,k) without an edge)

All findings are accepted, except that N6 and N7 need no change, as the report says.

- S1. The root module imports `SGCrit.QGXG.Crit`, and its text describes the new results. The axiom check has seven new lines (`core_down`,
  `exists_col`, `xg_colouring`, `xgks_colouring`, `xg_critical`, `xgks_critical`, `qg_critical_rec`). The outdated sentence was replaced: the
  edge-criticality of `QG(n,k)` needs the recursion and the lower bound for the chromatic number.
- S2. `SpecJ.lean` and `Crit.lean` say "part of the second sentence of Theorem 1.5", and `SpecJ.lean` says that the quadrangulation statement is not
  formalized.
- N1. The titles of `SpecJ.lean` and `Crit.lean` name the lower bound as a hypothesis.
- N2. `CoreDown.lean` credits the map `X ↦ core(X) - 1` to [KS17, Section 3].
- N3, N4. The wording in `ColInd.lean` and `Col.lean` was corrected as suggested.
- N5. `stmt_xgks_critical` and `xgks_critical` were added: for given `n` and `k`, the first part of [KS2, Theorem 1.1] implies the second.
- N6, N7. No change. The hypothesis `1 ≤ k` matches the papers, and the superfluous hypotheses of auxiliary lemmas do no harm.
- N8. `SpecH.lean` points to `SGCrit.SpecJ`.
- N9. The hand proof is not part of the library; the proof is given in version 6 of the note (Proposition 9.13).

The report compares with version 5 of the note. Version 6 states the recursion of Lemma 9.8 with its inclusions in both directions, and contains the descent
(Lemma 9.10), the equality (Proposition 9.11), the homomorphism (Corollary 9.12) and the colouring (Proposition 9.13); the documentation of the library
now refers to it.

## After the follow-up

O2 to O7 were changed as suggested, in the documentation of `SpecF.lean`, `SpecH.lean` and the root module and in the README. O1: the final build recorded in
`build_final/` was made after all these changes; it covers all 220 files, and the axiom check prints 106 lines, including one for `xgks_critical`.
