import SGCrit.Main
import SGCrit.Example
import SGCrit.Five
import SGCrit.SixE
import SGCrit.FromBU
import SGCrit.Lemma61Gen
import SGCrit.Example124

/-!
# Edges at regular vertices of Schrijver graphs are critical

Root module. The statements of Theorem 1.1 are in `SGCrit.Spec`; Theorem 1.1 is proved in `SGCrit.Main`
(`SGCrit.colouring`, `SGCrit.critical`, `SGCrit.critical_of_SchrijverBound`); `SGCrit.Example` checks
Example 2.2.
The statements of Section 5 (Theorem 1.2, five-chromatic Schrijver graphs, and Lemma 5.1) are in `SGCrit.Spec2`;
they are proved in `SGCrit.Lemma51` (`SGCrit.lemma51`, `SGCrit.lemma51_critical`) and `SGCrit.Five`
(`SGCrit.colouring5`, `SGCrit.thm12`). The statements of Section 6 (Theorem 1.3, six-chromatic Schrijver graphs, and
the forms of Lemmas 6.1 and 6.2 that its proof uses) are in `SGCrit.Spec3`; they are proved in `SGCrit.Lemma61`
(`SGCrit.lemma61`), `SGCrit.Lemma62` (`SGCrit.lemma62`) and `SGCrit.SixE` (`SGCrit.colouring6`, `SGCrit.thm13`).
The statements of version 4 of this Lean record (the note is unchanged, version 3: the named inputs from the
Borsuk graph bound of [ST20, Section 4.1]) are in
`SGCrit.Spec4`; Gale's lemma is proved in `SGCrit.Gale` (`SGCrit.gale_stmt`), the homomorphisms from Borsuk graphs
in `SGCrit.BorsukHom`, and the named inputs and Theorems 1.1–1.3 with the single named input `BorsukGraphBound` in
`SGCrit.FromBU` (`SGCrit.schrijver_BU`, `SGCrit.ST20_strong_BU`, `SGCrit.ST20_chromatic_BU`, `SGCrit.ST20_BU`,
`SGCrit.critical_BU`,
`SGCrit.thm12_BU`, `SGCrit.thm13_BU`).
The further statements of version 4 of this Lean record (Lemma 6.1 as stated in the note, Lemma 6.2 in general
position, and
the example in `SG(12,4)` of Section 7) are in `SGCrit.Spec5`; they are proved in `SGCrit.Lemma61Gen`
(`SGCrit.lemma61_gen`, `SGCrit.lemma61_gen_critical`), `SGCrit.Lemma62Gen` (`SGCrit.lemma62_general`,
`SGCrit.lemma62_general_critical`) and `SGCrit.Example124` (`SGCrit.example124`, `SGCrit.example124_critical`).
-/
