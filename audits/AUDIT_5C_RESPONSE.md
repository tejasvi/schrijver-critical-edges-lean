# Response to the second independent review (d = 7, the fixes of the first review, hygiene)

The review found nothing blocking (verdict: sound with fixes). It confirmed that the case analysis for `d = 7` is
correct and complete (k = 4 by certificates up to rotation; k = 5, 6 small shapes likewise; k = 7 by
`isRegular_of_noThree_eq` and Theorem 1.1; k ≥ 8 impossible), that the split coverage checks cover the whole vertex
lists, that `thm14_BU_567` is the formalized first sentence of Theorem 1.4 for `d = 5, 6, 7`, and that the fixes of
the first review were applied as stated. Its findings concern documentation; they were handled as follows. No
statement and no proof changed.

1. **S1.** The provenance sentence in `SGCrit.SpecD` now says that the colourings for `d = 7` and five for `d = 6` were
   obtained from the note's ancillary colourings by rotations and reflections of the cycle, and one for `d = 6` by the
   map of Lemma 7.1 from a colouring of `SG(12,3) - V'W'`; all colourings are checked in the kernel.
2. **S2.** The root docstring now says that the statements of `SGCrit.Spec4` were added in record version 4, which
   accompanied version 3 of the note.
3. **N1.** Theorem 1.4 statements are called the colouring part (the "if" direction) in `SGCrit.Thm14`,
   `SGCrit.D5Thm`, `SGCrit.D6Thm` and `SGCrit.D7Thm`; `d5_colouring`, `d6_colouring` and `d7_colouring` state their
   thresholds (`k ≥ 3`, `k ≥ 4`, `k ≥ 4`) in their docstrings.
4. **N2.** The example in `SG(12,4)` is placed in Section 9 of version 4 of the note (Section 7 of version 3) in
   `SGCrit.Spec5` and `SGCrit.Example124`.
5. **N3.** The root heading is now the title of the note's version 4, and the version map names the earlier title.
6. **N4.** The root docstring says that the finite checks (vertex lists, colouring certificates and coverage of all
   interlacing edges) are checked in the kernel.
7. **N5.** `AxiomsCheck/AxD5.lean` was removed in the first round of fixes, because the new lines of
   `AxiomsCheck/SGCritAxioms.lean` cover it; `#print axioms SGCrit.d5_critical_iff` was added, so that file now has 48
   lines.
8. **N6.** The five `set_option maxHeartbeats` lines in `SGCrit.SixC` and `SGCrit.SixD` are unchanged from record
   version 3 (Theorem 1.3); the verification text of the release states this exception.
9. **N7.** `SGCrit.SpecD` names both `thm14_colouring_567` and `thm14_BU_567`.
10. **N8.** `SGCrit.Spec5` says "record version 3" where the record is meant.
11. **N9.** The long lines in the changed docstrings were re-wrapped, the heading of `SGCrit.Spec4` is one line, the two
   theorems of `SGCrit.Thm14All` have docstrings, and the unused `covAll_append` was removed.

**Build.** After these changes the whole tree was compiled again from a fresh object directory (see the build record).
