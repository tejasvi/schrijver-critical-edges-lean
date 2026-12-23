# Response to Audit 4A (SGCrit version 4, first part: the named inputs from the Borsuk graph bound)

The review found no blocking problem (verdict: sound with fixes). It confirmed that the named input `BorsukGraphBound`
is a true classical theorem as formalised, that it is the only named input of every new theorem, and that the
proofs are sound. The eight findings concern documentation and the build record. They were applied as follows. One
corollary was added (item 4); no other statement and no proof changed.

1. **Attribution of Proposition 13 (should-fix).** The README's opening paragraph now reads: "derived here from a
   single named input: an equivalent form of the Borsuk–Ulam theorem for Borsuk graphs (Lovász 1983; Proposition 13
   of Simonyi and Tardos), following their Section 4.1". The README's description of the named input also says that
   the Borsuk graphs are due to Erdős and Hajnal.
2. **The results cited by the note (nit).** The opening paragraph now speaks of "the two results from the literature
   that these proofs use", and adds that the note also cites Proposition 21 of Simonyi and Tardos, which the Lean
   proofs replace by a direct check of the basic colouring.
3. **Coverage of Section 4.1 (nit).**
   - `SGCrit/BorsukHom.lean` is retitled "([ST20, Proposition 19], which contains Proposition 17)".
   - `stmt_schrijver` (module header and docstring of `SGCrit/Spec4.lean`) and the README now say "([ST20,
     Proposition 17]; obtained here from Proposition 19)".
   - The README names `SGCrit.uniform_gale` and `SGCrit.exists_hom`.
   - "Not formalised" now lists Lemmas 14 and 16 and Propositions 15 and 17 of Simonyi and Tardos as separate
     statements (weaker forms of Lemma 18 and Proposition 19).
4. **Theorem 20, second part (nit).** Rather than only documenting the upper bound, a corollary now states the
   chromatic number, as Theorem 20 does:
   - `stmt_ST20_chromatic` (`SGCrit/Spec4.lean`) says that, under the Borsuk graph bound, for `n ≥ 2k ≥ 2` and every
     vertex `V₀`, `SGminus n k V₀` has chromatic number exactly `n − 2k + 2`.
   - `ST20_chromatic_BU : stmt_ST20_chromatic` (`SGCrit/FromBU.lean`) proves it from `ST20_strong_BU` (the lower
     bound) and `sg_colorable` with `SGminus_le` (the upper bound).
   - The axiom check has one more line (25 in total). The docstring of `stmt_ST20_strong` now says that it is the
     lower bound and points to `stmt_ST20_chromatic`.
5. **Two generalisations (nit).** The module header and the docstrings of `borsukGraph` and `stmt_gale`, and the
   README, now say:
   - Definition 7 has no distinctness condition; this changes nothing for `ε ≤ 2` and only removes the loops of the
     literal definition for `ε > 2`;
   - `stmt_gale` holds for every `d ≥ 0` (Lemma 18 is stated for `d > 0`; the case `d = 0` is used by Proposition 19
     when `n = 2k`).
6. **Attribution details (nit).**
   - `stmt_gale` is now described as "the strong form of Gale's lemma shown by the proof of Lemma 3.5.1 in Matoušek's
     book, attributed there to an observation of Ziegler", in `SGCrit/Spec4.lean` and the README.
   - The README's Lovász reference has its pages (317–323), and the reference to Matoušek's book has the series,
     publisher and year (Universitext, Springer, 2003).
7. **"Version 4" (nit).** `SGCrit/Spec4.lean`, the docstring of `BorsukGraphBound` and the root module now say
   "version 4 of this Lean record (the note is unchanged, version 3)".
8. **Build record (nit, process).** The release is packaged from the final clean rebuild only (below): its `.out`
   files form `build_final/`, the SHA-256 of every Lean file is listed in `VERIFICATION.md`, and its waves are
   written into `lean/BUILD_ORDER.txt` and the README.

**Build.** After these changes all 32 Lean files of this part were compiled again from a fresh object directory,
with exit code 0 for every file, no messages from the library modules, and 25 `#print axioms` lines, all exactly
`[propext, Classical.choice, Quot.sound]`. The final build of version 4, which also contains the second part, is
described in `audits/AUDIT_4B_RESPONSE.md` and `VERIFICATION.md`; its compiler output is `build_final/`.
