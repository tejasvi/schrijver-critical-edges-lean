# Response to audit 8B (Theorem 1.5 from the recursion)

All findings are accepted. The fixes concern documentation; besides, one unused hypothesis (`1 ≤ k` in the auxiliary lemma `base_eq` of
`ConvRec.lean`) was removed. No statement of the note's results was changed.

- S1. `KSRecInv`, `KSRecEq` and the files `SpecH`, `SpecF`, `SpecG` and the root module now say that the note states parts (1) and (3) of Lemma 9.8 as
  equalities but part (2) only as an inclusion, that the opposite inclusions (`old`, `clone`, `fill`) are read off from the same steps of [KS17] and are
  not stated in the note, and that `KSRecEq` is therefore a stronger input than Lemma 9.8 as stated there.
- S2. The justification in the documentation of `KSRecInv` was replaced by the text suggested in the report, field by field, with the special cases
  `k = 1` and `n = 2k + 2` and with the order of the cloning steps as the reason for `clone`.
- S3. The root module, `SpecH`, `SpecF`, `Thm15Rec` and `Lab` now speak of the equality of Theorem 1.5. The root module and `SpecH` say that
  edge-criticality still uses [KS2, Theorem 1.1] and that the quadrangulation is not formalized.
- N1. "Vertices of `SG(n-1,k)`" and "vertices of `SG(n-3,k-1)`" are used in `Conv.lean` and `ConvRec.lean`.
- N2. `ConvRec.lean` says that there is no field for `E_3`, and that `E_3 ⊆ E_4` under `KSRecEq`.
- N3, N4. `Lab.lean` says which pairs are meant, that the identification with the label sets of [KS17] is the named input and is not proved, and that
  the values for `n ≤ 2k` and `EB(2k+1,k)` are not used.
- N5. `SpecH` says "the only named input of the statements below, except the last"; `Conv.lean`, `ConvRec.lean` and the root module say that the
  induction is not in the note.

After these changes the whole library was built again from an empty object directory.

## After the follow-up

- F1. The paragraph "Not formalised" of the README now names Lemma 9.8 and the opposite inclusions added to it as the named input `KSRecEq`.
- F2. The README points to the special cases `k = 1` and `n = 2k + 2` in the documentation of `KSRecInv`.
- F3. The README mentions the case `n ∈ B` and the start of the induction.
- F4. The header of `ConvRec.lean` agrees with the documentation of `KSRecInv`.

The final build recorded in `build_final/` was made after all these changes.
