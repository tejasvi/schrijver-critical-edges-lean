# Response to audit 11B

The audit found no blocking point. All findings were handled as follows. After this audit only comments and documentation strings were changed (checked by a program that compares the files without comments).

- **S1.** Fixed. The remaining places now say that version 7 of the note has the first sentence of Theorem 1.4 for d = 5, 6, 7, and that the same statement is proved here for d = 8.
- **N1.** Fixed. `SpecM.lean` says that the description of the remaining edges of SG(19,5) is not proved in Lean and that nothing is claimed about them.
- **N2.** Fixed for d = 8 and d = 9: the words lie above rotated or reversed certified words.
- **N3.** Fixed as suggested, also for d = 8.
- **N4.** Fixed. The recursion of `Table.lean` is used for d = 9.
- **N5.** Fixed.
- **N6.** Fixed. `SpecM.lean` says that `stmt_from 8 5` is the same as `stmt_thm14_all 8`.
- **N7.** Not changed. The six certificates that no digit names are checked like the others and do no harm.
