# Response to the independent review of the Lean proofs of Theorem 1.4 (note version 4)

The review found nothing blocking (verdict: sound with fixes). It confirmed that `stmt_thm14_colouring d` and
`stmt_thm14_BU d` faithfully state the first sentence of Theorem 1.4 (colouring part, with no named input; criticality,
with the Borsuk graph bound as the only named input), that `stmt_cor73` faithfully states Corollary 7.3 for edges, and
that the reduction to finite checks is sound at each of the eight points it was asked to check. The findings concern
documentation and the build record; they were handled as follows. No statement and no proof changed.

1. **S1, d = 7.** The data modules for `d = 7` were completed while the review ran. They are built from the colourings
   in the note's ancillary files, moved to one edge of each rotation class by rotations and reflections of the cycle and
   checked in the kernel. `SGCrit.D7Thm` proves `thm14_colouring_7` and `thm14_BU_7`, and `SGCrit.Thm14All` collects
   `d = 5, 6, 7` (`thm14_colouring_567`, `thm14_BU_567`). The documentation of `SGCrit.SpecD` and of the root module
   now says that the first sentence is formalized for `d = 5, 6, 7` and that the second sentence is not.
2. **S2, default build and axioms.** The root module now imports `SGCrit.Thm14All`, so `lake build` builds Corollary 7.3
   and Theorem 1.4 for `d = 5, 6, 7` with all their data modules. `AxiomsCheck/SGCritAxioms.lean` has 13 new lines
   (`cor73`, `thm14_BU_of_colouring`, `d5_colouring`, `d6_colouring`, `d7_colouring`, `thm14_colouring_5`, `_6`, `_7`,
   `thm14_BU_5`, `_6`, `_7`, `thm14_colouring_567`, `thm14_BU_567`). The record is a clean rebuild of the frozen tree,
   with per-file SHA-256 sums (see the build record).
3. **S3, version text.** Lemma 7.1 is now called "Lemma 7.1 of the note (version 4)" in `SGCrit.SpecC` and
   `SGCrit.Contract`, without the sentence about version 3; the description of rule (iv) follows the version-4 text.
   The root docstring has a paragraph on version 4 of the note (Lemma 7.1, Corollary 7.3, Theorem 1.4, named input, what
   is not formalized) and a map between versions of the record and of the note. `SGCrit.Spec4` and `SGCrit.Spec5` now
   say that record version 4 accompanied version 3 of the note, and the example in `SG(12,4)` is placed in Section 9 of
   version 4 (Section 7 of version 3), also in the root docstring.
4. **N1–N3.** The bullet on `stmt_cor73` states `d ≥ 1` and `K ≥ 2`; `AllCompSmall` is described as a condition on
   `C_n[V ∪ W]`; the colouring statement is called the colouring part (the "if" direction).
5. **N4.** `SGCrit.Thm14` is titled as a proof module and points to `SGCrit.D6Thm` and `SGCrit.D7Thm`.
6. **N5.** The docstring of `SGCrit.Cert` describes `VertsComplete` correctly (defined through `powersetCard`, proved for
   `cycSets`) and lists the parts of a certificate; the unused `Decidable` instance was removed.
7. **N6.** The scratch files were removed from the source tree.
8. **N7.** `SGCrit.SpecD` says how the finite checks differ from Section 8 (every edge with `0 ∈ V`, resp. one edge in
   each rotation class, at the level `k = K`; Corollary 7.2 only inside `corL`; Corollary 7.4 not formalized) and where
   the colourings for `d = 7` and six for `d = 6` came from.
9. **N8.** `thm14_BU_567` and `thm14_colouring_567` state the formalized part of Theorem 1.4 in one theorem each.
   `d5_critical_iff` is kept as it is (it is proved before the transfer lemma exists in the import order).
10. **N9.** `allCompSmall_iff : AllCompSmall V W ↔ ¬ HasThree V W` was added next to `cor73`.
