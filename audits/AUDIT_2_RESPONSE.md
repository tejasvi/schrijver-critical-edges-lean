# Response to Audit 2 (SGCrit version 2: Theorem 1.2 and Lemma 5.1)

The review found no blocking problem (verdict: sound with fixes). All eleven findings concern documentation or the
release build. They were applied as follows. No statement and no proof changed; only docstrings, the README and the
build record changed.

1. **One-run case in the module docstring of `SGCrit/Five.lean` (should-fix).** Fixed with the reviewer's text.
   The first bullet now says that a single run (`D = {0, 1, 2}`), and two runs whose nonempty arcs both have odd
   length, give `{V, W}` as the only special edge and use the basic colouring. Otherwise `D` has two runs whose
   nonempty arcs both have even length, and Lemma 5.1 applies with `c` the run of one element.
2. **Numbering of [ST20] (should-fix).** The README, and the module docstrings of `SGCrit/Spec2.lean` and
   `SGCrit/Five.lean`, now identify [ST20] (Simonyi and Tardos, Acta Math. Hungar. 161 (2020)). They state that its
   results are numbered as in arXiv:1912.03724v1, as in the note.
3. **"Covers the same edges" in `SGCrit/Five.lean` (nit).** Replaced by the README's wording: the split by the
   parities of the arcs is also exhaustive; it uses Theorem 1.1 only when all three arcs are even, and Lemma 5.1
   otherwise, including some cases where `V` or `W` is regular; when neither end is regular, the two odd arcs are the
   note's `{w}` and `{v}`.
4. **`Interlacing` and alternation (nit).** The module docstring and the docstring of `Interlacing` in
   `SGCrit/Spec2.lean`, and the README, now say the following. For the two ends of an edge the definition says that
   the elements of `X` and `Y` alternate along `C_n`, as in the note. The module docstring adds that this
   equivalence is not used, and not proved, in Lean.
5. **Formal reading of Lemma 5.1 (nit).** The docstrings of `stmt_lemma51` and `stmt_lemma51_critical` and the
   README now say two things. Formally, every special edge is `{V, W}` or `{X, Y}`, which also allows
   `{X, Y} = {V, W}`, so the statement slightly generalises the lemma. And `c − 1 ∈ Y` is written as "every `x` with
   `cycSucc x = c` lies in `Y`".
6. **Classification sentence in the README (nit).** Now: each end of a special edge agrees with `V` on all
   components, on none, on all but exactly one, or on exactly one (`Norm5.classify`).
7. **"Only if" direction of Theorem 1.2 (nit).** The README now says that this direction is the named input
   `premise_ST20 (2k+3) k` itself, in contrapositive form, as in the note, which cites [ST20, Theorem 20] for it.
   Its first paragraph says that the results the note cites from the literature enter as named inputs.
8. **Index conventions (nit).** `SGCrit/Five.lean` now writes `D = Fin n \ (V ∪ W)`. The README says that the
   note's `D = {1, a, b}` is `D = {0, a, b}` in Lean, with `a` and `b` one smaller.
9. **Docstring of `exists_norm` (nit).** Now: "If `0 ∈ D` and `n - 1 ∉ D`, then `D = {0, a, b}` with
   `0 < a < b ≤ n - 2`."
10. **Root module docstring (nit).** Now: "The statements of Theorem 1.1 are in `SGCrit.Spec`; ..."; the next
    sentence names `SGCrit.Spec2` for Section 5.
11. **One full build (nit, process).** The release folder records one clean build of the final files: all 15
    files, compiled in dependency order into an empty object directory. Its compiler output is in `build_final/`,
    and its axiom output is in `build_final/AxiomsCheck_SGCritAxioms.out`. The README now explains "waves" (groups
    of files compiled in parallel, each file importing only files of earlier waves).

Release build (after these changes): all 15 Lean files compiled with exit code 0, in 13 waves, into an empty
object directory. The 14 library modules produced no compiler output (no errors, no warnings). All 12
`#print axioms` lines report `[propext, Classical.choice, Quot.sound]`.
