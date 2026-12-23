# Response to Audit 4B (SGCrit version 4, second part: Lemma 6.1 in general, Lemma 6.2 in general position, the example in SG(12,4))

The review found no blocking problem (verdict: sound with fixes). It confirmed that `Lemma61Hyp` with
`stmt_lemma61_gen` matches Lemma 6.1 of the note clause by clause, that `stmt_lemma62_general` is equivalent to
Lemma 6.2, that every set and every listed vertex of the `SG(12,4)` example is translated correctly, and that the
proofs are sound. The eight findings concern documentation and the build record. These modules are released together
with the named inputs from the Borsuk graph bound as version 4 of the record, so the docstrings and the README now
say "version 4" where the reviewed files said "version 5". The findings were applied as follows; no statement and no
proof changed.

1. **The unformalised parts of the `SG(12,4)` paragraph (should-fix).**
   - The README's "Not formalised" list now names, in Section 7, the discussion of the basic colouring by maxima, and,
     in the paragraph "Interlacing edges", the status of Conjecture 1 of Simonyi and Tardos, the conclusion drawn from
     the vertices `U` (that neither `X` nor `Y` can be recoloured, so that no basic colouring works for this edge), the
     remark on the second hypothesis of Lemma 5.1, and the vertices `S*` and `U_a`; the computations are listed after
     them.
   - The README's bullet for the example adds: "The conclusion that the note draws from these vertices is not
     formalised."
   - The docstring of `stmt_example124` now says "(from which the note concludes, without a Lean proof here, that
     neither `X` nor `Y` can be recoloured …)".
2. **Criticality under the Borsuk graph bound (nit).** The README now says that the criticality forms of the two
   lemmas follow from the Borsuk graph bound with `schrijver_BU`, that this combination is not stated as a separate
   declaration, and that for the example it is `example124_critical`.
3. **The generalisation in Lemma 6.1 (nit).** The docstring of `Lemma61Hyp` and the README now say that the `e_i` may
   include `{V, W}`, which slightly generalises the lemma, and that "distinct" means that `Z_i = Z_j` or `Z_i = Y_j`
   forces `i = j`.
4. **The hypothesis `2 ≤ fwd (a+1) b` (nit).** The docstring of `stmt_lemma62_general` and the README now explain that
   it is part of "two runs": with the bound on `P` it says that `{a, a+1}` and `{b, b+1}` are separate runs, and it
   excludes `b = a + 2`.
5. **The vertices `U` (nit).** The README now says "some vertex `U` disjoint from `Z` has `U ∩ D = {c}` (the proof
   uses the eight vertices listed in the note)".
6. **The names `lemma62_gen` and `lemma62_general` (nit).** The header of `SGCrit/Lemma62Gen.lean` and the README now
   say that `lemma62_general` is not to be confused with `SGCrit.lemma62_gen` of `SGCrit/Lemma62.lean`, the rotated
   form with `n = 2k + 4` as a hypothesis. No declaration was renamed.
7. **Build record (nit, process).** The release is packaged from the final clean rebuild only (below): its `.out`
   files form `build_final/`, the SHA-256 of every Lean file is listed in `VERIFICATION.md`, and its 23 waves are
   written into `lean/BUILD_ORDER.txt` and the README.
8. **Long lines (nit).** The README's opening paragraph and the two long lines of `SGCrit/Lemma62Gen.lean` are rewrapped
   at 120 characters.

**Final build.** After these changes all 36 Lean files of version 4 were compiled again from a fresh object
directory, in the 23 waves of `lean/BUILD_ORDER.txt` (09:51–09:55 UTC). Every file returned exit code 0. The 35
library modules printed nothing, and all 31 `#print axioms` lines are exactly `[propext, Classical.choice,
Quot.sound]`. The SHA-256 of every source file equals the hash recorded by that build (36/36), and the files of
version 3 other than the root module and the axiom check are unchanged. The compiler output of this build is
`build_final/`.
