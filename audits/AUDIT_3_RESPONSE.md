# Response to Audit 3 (SGCrit version 3: Theorem 1.3, Lemmas 6.1 and 6.2)

The review found no blocking problem (verdict: sound with fixes). All ten findings concern documentation or the
release build. They were applied as follows. No statement and no proof changed; only docstrings, the README and the
build record changed.

1. **The four-run case (should-fix).** The module headers of `SGCrit/SixC.lean`, `SGCrit/SixD.lean` and
   `SGCrit/SixE.lean`, and the docstring of `k1111t`, now give the full case split.
   - All components even: `V` is regular, and Theorem 1.1 applies.
   - All odd: Lemma 6.1, after exchanging `V` and `W` if `1 ∈ W`.
   - Exactly two odd, and some element of `V` has both neighbours in `D`: it is rotated to `1`, and `k1111v` applies
     (Lemma 6.1 with three special edges, or `V` regular).
   - Exactly two odd, and no element of `V` has both neighbours in `D`: `W` is regular, and Theorem 1.1 applies with
     `V` and `W` exchanged.
   The README lists the same cases.
2. **Module headers (nit).** Each header now describes only the declarations of its own file. The intersections,
   the exchange of `V` and `W` and the rotations are referred to `SGCrit.SixTools`. `SGCrit.SixA` is titled "tools
   for the case analysis", and `k211` is referred to `SGCrit.SixD`.
3. **Location of the proofs (nit).** `SGCrit/Spec3.lean` now names `SGCrit.Lemma61` (`lemma61`), `SGCrit.Lemma62`
   (`lemma62`) and `SGCrit.SixE` (`colouring6`, `thm13`), and the files of the case analysis. The root module also
   names `SGCrit.lemma61` and `SGCrit.lemma62`.
4. **Colouring parts (nit).** The header of `SGCrit/Spec3.lean` now calls both lemmas "colouring part". It adds that,
   for both lemmas, criticality follows from the colouring under the named input `premise_LS n k`
   (`critical_of_colorable`). The README labels Lemma 6.1 "case of at most two colours".
5. **Docstring of `exists_norm6` (nit).** Now: "If `0 ∈ D` and `n - 1 ∉ D`, then `D = {0, a, b, c}` with
   `0 < a < b < c ≤ n - 2`."
6. **Docstring of `thm11_of` (nit).** Now: "With four runs of one element: if every element of `W` has a neighbour in
   `V ∪ W`, then `V` is regular (`regular_of`), and Theorem 1.1 gives the colouring."
7. **Header of `SGCrit/Lemma61.lean` (nit).** Now: "Suppose that every element of `U ∩ D` lies in `B(U)`. If
   `U ∩ D = {x}`, the argument of Lemma 5.1 gives a contradiction. Otherwise `U ∩ D = {c, c'}` with `c ≠ c'`, and the
   counting hypothesis gives one."
8. **`premise_ST20` in the frozen file `SGCrit/Spec2.lean` (nit).** The file is unchanged. The README says that
   `premise_ST20` is used only for the "only if" directions of Theorems 1.2 and 1.3.
9. **README (nit).** The README for version 3 covers the following.
   - It covers Theorems 1.1–1.3 and Lemmas 3.1, 5.1, 6.1 (case of at most two colours) and 6.2 (after a rotation).
   - It places the computations in Section 7, lists 17 axiom lines, and gives the 26 files in the waves of the build.
   - It states where the basic colouring replaces [ST20, Proposition 21]: one run of `D`, and two runs whose
     components have odd size.
   - It describes the four-run deviation as in item 1.
   - Its "Not formalised" list names Remark 4.1, Lemma 6.1 with more than two colours, Lemma 6.2 in general position,
     the remark after the proof of Theorem 1.3 (the case `k = 2`, by [ST20, Theorem 26]), [ST20, Theorem 20] (the
     named input), and the computations.
10. **One full build (nit, process).** The release folder records one clean build of the final files: all 26 files,
    compiled in dependency order into an empty object directory. Its compiler output, including the axiom output, is
    in `build_final/`.

Release build (after these changes): all 26 Lean files compiled with exit code 0, in 21 waves, into an empty
object directory. The 25 library modules produced no compiler output (no errors, no warnings). All 17
`#print axioms` lines report `[propext, Classical.choice, Quot.sound]`.
