# Response to AUDIT_6A (the non-critical edge of SG(9,2): Theorem 1.4, second sentence, d = 5)

Verdict of the review: SOUND WITH FIXES (0 blocking, 2 should-fix, 5 nits). All findings are about documentation or
the build record; no statement or proof changed. The fixes:

- **S1 (fixed).** `SGCrit/D5WSem.lean`, docstring of `colorable_of_del`, now: "If `cnf` is unsatisfiable and
  `SG(9,2) - VW` has a proper colouring with `m` colours, then so has `SG(9,2)`: for `m ≤ 6` the colouring itself is one
  (`col_ne`), and for `m ≥ 7` there is one by `sg_colorable`." The module docstring now says the same ("`SG(9,2) - VW`
  and `SG(9,2)` have proper colourings with the same numbers of colours").
- **S2 (fixed by the final build).** The docstring of `SGCrit/SpecD.lean` was updated after the development build (the
  second sentence of Theorem 1.4 is now stated in `SGCrit.SpecE` and proved for `d = 5`). The development round after
  the fixes compiled `SpecD`, `Rup`, `SpecE` and `D5WSem` with exit code 0 and no output. The final build then compiled
  the whole frozen tree, 187 Lean files including `SpecD` and `SpecE`, from an empty object directory in two
  consecutive parts (91 and 96 files): exit code 0 for all 187, no output from the 186 library modules, and 53/53
  `#print axioms` lines within `[propext, Classical.choice, Quot.sound]`. The hashes recorded by the build equal those
  of the frozen tree and of the released files (`VERIFICATION.md`).
- **N1 (fixed).** "with no named input" removed from `not_critical_of_unsat` and from the module docstring of
  `SGCrit/D5WSem.lean`; both now say that no lower bound on `χ(SG(9,2))` is used. "With no named input" is kept only
  for the final theorems `d5_edge` and `thm14_second_5`, which have no hypotheses.
- **N2 (fixed).** The checking script now names `SGCrit/D5WGen.lean`.
- **N3 (noted).** In the final build the kernel check `D5WCheck` took 20 s and 3.8 GB of memory; the release text says
  "about half a minute and 4 GB".
- **N4 (noted).** The request named one script, not two, and the symmetry breaking does depend on the clique (through
  `col_ne`); no Lean change.
- **A slip in the review.** The header says that all 57 lines of the axiom report are standard; the report has 53
  lines (the 48 of the previous version and the 5 new ones), all standard.
- **N5 (fixed).** `propagate` docstring in `SGCrit/Rup.lean`: "From each hint clause the literals whose negation is
  assumed are dropped; if none is left, this is a conflict (success); if exactly one is left, it is assumed in turn;
  otherwise the check fails."
