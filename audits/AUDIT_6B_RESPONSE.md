# Response to AUDIT_6B (Section 9 of the note, version 5: Theorem 1.5, QG(n,k) = XG(n,k))

Verdict of the review: SOUND WITH FIXES (0 blocking, 1 should-fix, 7 nits). No statement or proof was found wrong.
The fixes:

- **S1 (fixed).** The module docstrings of `SGCrit/SpecF.lean` and `SGCrit/QGXG/Thm15.lean`, the docstring of
  `stmt_thm15` and the root docstring now say: "`XG n k` is defined from Section 9 of the note, which identifies its
  almost-interlacing pairs with the alternators of [KS2]; that identification is not formalized, and the named input
  from [KS2, Theorem 1.1] is read through it. The statement that `XG(n,k)` is a quadrangulation of `RP^{n-2k}` is not
  formalized." The optional corollary is added: `qg_critical` (under the hypotheses of Theorem 1.5, every edge of
  `QG(n,k)` is critical).
- **N1 (fixed).** The unused hypothesis of `I_pair` is removed (and the argument at its two uses).
- **N2 (fixed).** The module docstrings of `Base`, `L2b`, `L3` and `L4b` now describe only their own declarations and
  point to the next module for the rest.
- **N3 (fixed).** The `disj` docstring now says: "The note assumes only that the pairs in `EB(n − 2, k − 1)` are disjoint;
  its proof uses that labels are vertices, which holds by the construction. Here this is a hypothesis, and only its
  vertex part is used for `EK(n − 3, k − 1)`."
- **N4 (taken).** The hypothesis `χ(XG(n,k)) = n − 2k + 2` is removed from `stmt_thm15`: the bound
  `χ(XG(n,k)) ≤ n − 2k + 2`, the only part used, is now proved (`xg_colorable`: colour `A` by
  `max (max A) (2k − 1) − (2k − 1)`). The named inputs of Theorem 1.5 are now the recursion `KSRec` (Lemma 9.8),
  `χ(QG(n,k)) ≥ n − 2k + 2` ([KS17, Theorem 1]) and the criticality of every edge of `XG(n,k)` ([KS2, Theorem 1.1]).
- **N5 (fixed).** The root docstring now says that record version 6 accompanies version 5 of the note, which adds
  Section 9 and moves the remarks, including the example in `SG(12,4)` (Section 9 of version 4), to Section 10.
- **N6 (fixed).** The docstrings of `KSRec` and `g'` cite [KS17, Lemma 3] for `V_0(m,k) = V(m − 1,k)`, and the `KSRec`
  docstring says that it also encodes that the labels are vertices (by the construction).
- **N7 (done).** The development round after the fixes rebuilt the Section 9 chain, the statements, the root module and
  the axiom check (rc 0; only the axiom check prints, 67 lines, all within `[propext, Classical.choice, Quot.sound]`).
  The final build compiles the whole frozen tree (202 Lean files) from an empty object directory.
- **Location in the note.** The request placed Lemma 9.8 at lines 470–482; it is at lines 459–477 of the note's
  `main.tex`. Noted.
