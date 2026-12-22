# Response to Audit 1 (Lean check of "Edges at regular vertices of Schrijver graphs are critical")

Verdict of the audit: SOUND WITH FIXES, no MUST findings. All findings are addressed below. The fixed tree was
rebuilt from scratch in dependency order (11 modules, all rc 0, no warnings, no errors). Each of the six
`#print axioms` lines reports `[propext, Classical.choice, Quot.sound]`. Checksums of the frozen file set are at
the end.

## SHOULD findings

**1. Re-run the build and the axiom check on the final file set.** Done. The final build compiled `SGCrit/Example.lean`
and the axiom check, renamed `AxiomsCheck/SGCritAxioms.lean`, together with every other module. The six axiom lines
cover `SGCrit.colouring`, `SGCrit.critical`, `SGCrit.critical_of_SchrijverBound`, `SGCrit.Edge.key`,
`SGCrit.Edge.colour_proper` and `SGCrit.Example.example_2_2`. The file set is frozen by the checksums below. The
example's docstring does not claim that `{X, Y}` is the only other special edge, and that claim is not formalised.

**2. Docstrings that call colouring-only results "Theorem 1.1".** Fixed with the suggested wording:
- `Colouring.lean` module header: "the colouring part of the proof of Theorem 1.1 (from Lemma 3.1)".
- `colour_proper`: "Colouring part of the proof of Theorem 1.1 (from Lemma 3.1): `f` is proper on `SG(n,k) - VW`."
- `exists_colouring`: "Theorem 1.1, colouring part, for a normalised edge: a map from subsets of `Fin n` to the
  colours `s` and `D` that is proper on `SG(n,k) - VW`."

## NOTE findings

**3. min(X Δ V) = min Q_e is stated but not formalised.** Both places in `Special.lean` (module header and the
`IsZe` docstring) now add: "by the remark after the definition of `c_e` in Section 2 of the note; components are not
formalised here".

**4. Two small docstring inaccuracies in `Key.lean`.** Fixed: "(part of property (P1))", and "an element of `V`"
in the docstring of `IsT`.

**5. Attribution and naming of the premise.** The attribution now reads "Schrijver's theorem (1978), extending
Lovász's bound (1978)", in the `Spec.lean` header and in the docstring of the global premise. The global premise is
renamed `LovaszSchrijver` → `SchrijverBound`, and its corollary `critical_of_LS` → `critical_of_SchrijverBound`.
The per-instance premise keeps its agreed name `premise_LS`. None of the statements changed.

**6. Release packaging.** Added:
- a root module `SGCrit.lean`;
- `lakefile.toml`, pinning Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`;
- `lean-toolchain` (`leanprover/lean4:v4.35.0`).

The folder `audit/` is gone: its file now lives at `AxiomsCheck/SGCritAxioms.lean` and imports the root module.
The release README is drafted separately. It says what is formalised: Theorem 1.1, through Lemma 3.1, and
Example 2.2. It also says what is not: the remark at the end of Section 4, and the computations in the abstract and
Section 5 (the SG(18,6) and SG(12,4) examples, the runs for n ≤ 27, the SAT runs).

## Frozen file set (sha256)

```
065c18e77ebc63a3e359d751d1b4d01adaa39bf0a42d59f7d5505325bb8b516b  SGCrit/Spec.lean
c0faea480b33914ae61a5728de6aa7ae08c1c1c90e0151880a8f8a9ea9b1e645  SGCrit/Basic.lean
8fc4419e758fb7cb3c43d2cdf07168ce61f143b7465851f192eee3c531f97b8c  SGCrit/Structure.lean
b5eb1b2f14eeae882804dc397cb001a60540a340ad912d52463963b4a9a4b44d  SGCrit/Count.lean
3ed48d628b34b8d97783779bd0792057343a4e58bb55c33d427a1ebaed93a484  SGCrit/Key.lean
0002e999fc15cedda6cdfc2fff9979f4a4d4ada53954713154770fd562b65bfd  SGCrit/Special.lean
7d27cb579454ffc1c3517a5d2ec1f0f440942b94a1e9238254759f9e5a30ed9d  SGCrit/Colouring.lean
8551a9f7a39aa7c49ec1843ebcde668d76fb5307bf0d7788dbd047942c505214  SGCrit/Example.lean
69da3a5e41a7e5245c2b29a56bad6b0d7267cd69f46b31823f54dea5ff05d7ce  SGCrit/Main.lean
282d4cb4464f683ecdf2ab6c42425cbdc03413cb1f576315d43e54995d49863f  SGCrit.lean
42fc02ba44a795a954b36b57571ee7fae17085d27f1f88e0a7b7e0ee6245621a  AxiomsCheck/SGCritAxioms.lean
ff95dab9ba60dcfad1a263599a4efac3c0843c873a8d57f5156a9c959e383ce4  lakefile.toml
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  lean-toolchain
```

## Release wording (after this response)

For the release, the docstrings of `SGCrit/Spec.lean` and `SGCrit/Main.lean` say "with no named input" instead of
"premise-free" and "named input" instead of "named premise". Nothing else changed; the identifiers, including
`premise_LS`, are unchanged. The release build of the final files compiled all 11 modules with no errors and no
warnings, and the six axiom lines are unchanged. The final checksums are in `VERIFICATION.md` and `SHA256SUMS`.
