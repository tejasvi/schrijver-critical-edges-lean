# Response to audit 12A

The audit found nothing blocking and nothing that should be fixed before publication. The nine nits were handled as follows.

- **N1.** Fixed. The header of `SpecN.lean` names the two statements that `ChainThm.lean` proves.
- **N2.** Fixed. The header says that `r = 0` and `d = 0` are allowed and give no further edges with `d ≥ 1`, and that Theorem 4.2 is contained for `d ≥ 1` and `r = 1`.
- **N3.** Fixed. The header of `ChainKey.lean` says "the first position in `V ∪ W`".
- **N4.** Fixed. The fields `alt` and `room` have documentation strings, and the first one says where interlacing is used.
- **N5.** Used. `stuck_cases` now records `U ∩ D` and all elements of `U` in `V ∪ W`, and the new theorem `lemma45` is Lemma 4.5 of the note with its three forms.
- **N6.** Fixed. The unused lemma was deleted.
- **N7.** Fixed. `no_typeA` and `no_typeB` have documentation strings that say what is assumed.
- **N8.** Fixed. The new definition is now `SpecialEdge`, and `InT` is now `InVW`.
- **N9.** Fixed. The summary in the root module says that there are conditions, and it describes the vertices of Lemma 4.5 correctly.

The changes for N5, N6 and N8 concern the Lean code; the statement `stmt_chain` changed only in the name of the definition `SpecialEdge`. The same auditor looked at these changes; see the end of the report.

Follow-up:

- **F1.** Fixed. The title of `ChainStuck.lean` names the full lemma. In the Lean files, only this comment changed after the follow-up. The clean build and the axiom check, with the line for `lemma45`, were run on the final files.
