# Response to audit 10A

The audit found no blocking point. All findings were handled as follows.

After the audit the files were extended. Following the last remark in section 6 of the report, the record now also proves the second statement of Lemma 10.4 (Fan's lemma for sign
vectors), Proposition 10.7, Corollary 10.8 and, with it, the second statement of Theorem 1.6 (the circular chromatic number for even n). The new files are `SGCrit/Ordered/Fan.lean`,
`SGCrit/Ordered/Zigzag.lean` and `SGCrit/Ordered/Circular.lean`; the new statements are in `SGCrit/SpecL.lean`. In `Tucker.lean` the count is now a theorem of its own (`ZT_sg`,
`exists_counted`), from which both lemmas follow, and in `Bound.lean` the labelling and Lemma 10.5 are (`lab`, `lab_swap`, `lab_ok`). The same auditor reviewed these changes; see the
follow-up at the end of the report.

- **S1.** Fixed. The number of declarations in the README is now filled in from the axiom check.
- **S2.** Fixed. The header of `Bound.lean` names Meunier's proof, with the reference, and the comparison in Section 10 of the note.
- **N1.** Fixed. `SpecL.lean`, the root module and the README now name what is not formalized: Lemmas 10.1 to 10.3 as stated in the note, Remark 10.6 and Propositions 10.9 to 10.12.
- **N2.** Fixed. The README says that the prism and the cone give the chains with `+` at the last coordinate, and that the others arise from these by changing all signs.
- **N3.** Fixed. The remark that t + 2k − 1 is best possible and the unnumbered statements at the beginning of Section 10 are listed under "Not formalised".
- **N4.** Fixed. The header of `Bound.lean` says that c = 0 on the sets that are not vertices.
- **N5.** Fixed. The documentation strings of `fe` and `vs` name the condition on the number of blocks.
- **N6.** Fixed. The header of `Tucker.lean` has the reference to Fan, says "modulo 2", and says that the description of `ZT` as the sum over all maximal chains is an explanation that the
  proof does not need.
- **N7.** Fixed. The README has the references for the lemmas of Tucker and Fan and points to the earlier Lean proof of an octahedral Tucker lemma by J. P. Traverso Gianini.
- **N8.** Fixed. The hypothesis `1 ≤ k` was removed from `lt_last` and `isV_vs`.
- **N9.** Not changed. The statement of Corollary 1.7 follows the text of the note.
- **N10.** `star` is now `more_blocks`. The other names are kept; their documentation strings explain them.
- **N11.** Fixed. The comment introduces the element `x`.
- **N12.** Fixed. The names that were opened and not used were removed.
- **N13.** Fixed. The root module and the README say which results are meant, and the short forms of Corollary 1.7 have the condition k, t ≥ 1.

Follow-up:

- **F1.** Fixed. The remark that the condition on n cannot be dropped is listed under "Not formalised".
- **F2.** Fixed. The documentation string of `lab` says that the colours of the note are positive and names the colours c + 1.
- **F3.** Fixed. The README says that the lemmas of Tucker and Fan are stated in `Tucker.lean` and `Fan.lean`.
- **F4.** Fixed. The name was removed.
- **F5.** Fixed. (a) The headers of `Zigzag.lean` and `Circular.lean` and the README say that the deductions from Proposition 10.7 are as in the paper of Simonyi and Tardos. (b) `SpecL.lean` and the README
  name Chen's result for KG(n,k).

These last changes concern documentation strings and one line that opened a name; no statement and no proof was changed after the follow-up.
