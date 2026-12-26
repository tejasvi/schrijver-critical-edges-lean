# Response to audit 11A

The audit found no blocking point. All findings were handled as follows. After this audit the case d = 9 was added; it was reviewed by the same auditor in a second report.

- **S1.** Fixed. No documentation string speaks of "Theorem 1.4 for d = 8" any more. The statement files and the root module say that version 7 of the note has the first sentence of Theorem 1.4 for
  d = 5, 6, 7, and that the same statement is proved here for d = 8.
- **S2.** Fixed. The two places now refer to the Lean statement `stmt_long`.
- **N1.** Fixed. The header of `SpecM.lean` names all modules with the proofs.
- **N2.** Fixed. `HasRun` is now `HasArc`.
- **N3.** Fixed. The header of `Word.lean` explains the relation to the shapes (s; r) of Section 7 of the note, and `good_of_below` and `good_levels` name Corollaries 7.2 and 7.3.
- **N4.** Fixed. The documentation string of `Good` says that the condition is empty for a word with an odd sum.
- **N5.** Fixed. The documentation string of `exOK` says what the check asks if an exception is one end of the deleted edge.
- **N6, N7, N8.** Fixed as suggested.
- **N9.** Not changed. The hypothesis `1 ≤ d` is kept, so that the statement has the form of the paper.
- **N10.** Not changed. The files `Special.lean` and `Colouring.lean` of earlier versions stay as they are.

Two remarks of the report were not used. The stronger form of `stmt_long`, in which the run of D before the long component may have any length, is not proved in Lean. The certificate that is not needed for the
coverage was left in place.
