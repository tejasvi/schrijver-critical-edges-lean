# Response to the independent review of the contraction lemma (Lemma C')

The review found no blocking problem (verdict: sound with fixes). It confirmed that the statements are faithful to the
lemma (the relabelling is a cyclic-order-preserving bijection onto `[n] ∖ {x, x+1}`, `pre x V` and `pre x W` are `V'`
and `W'`, conclusions (0)–(3) are captured, and the criticality form is faithful under `premise_LS n k`), that the
proofs are sound, and that the 34 other modules are unchanged. The four findings were applied as follows; no statement
and no proof changed.

1. **The source of the lemma (should-fix).** The docstrings of `SGCrit/SpecC.lean` and of the root module no longer
   cite an internal document. They now say that the contraction lemma is intended for a later version of the note and
   is not in version 3. When that version exists, the statements will be compared with it and the docstrings will give
   its numbering.
2. **Rule (iv) of `φ` (nit).** The module header of `SGCrit/Contract.lean` now says that `delC` deletes the least
   element (by label) of `A ∩ W`, or of `A`, where the map described with the lemma deletes the first element after
   `x + 2` in cyclic order; that the proof uses only that an element of `W` is deleted when `A` avoids `x, x+1, x+2`
   and meets `W` (then `A ∩ W = A ∩ W'`); and that the statement only claims that some such map exists.
3. **Build record (nit, process).** Nothing is released now. If these modules are released, the build record will come
   from a clean rebuild, with `SGCrit/SpecC.lean` and `SGCrit/Contract.lean` in the waves noted by the review, and the
   README will have a section on the lemma.
4. **Unused hypothesis (nit).** `hx2W` was removed from `lemmaC`.

**Build.** After these changes all 38 Lean files were compiled again from a fresh object directory (10:28–10:31 UTC).
Every file returned exit code 0; the 37 library modules printed nothing, and all 34 `#print axioms` lines are exactly
`[propext, Classical.choice, Quot.sound]`. The SHA-256 of every source file equals the hash recorded by that build
(38/38).
