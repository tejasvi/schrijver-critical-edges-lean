import SGCrit.Main
import SGCrit.Example
import SGCrit.Five
import SGCrit.SixE
import SGCrit.FromBU
import SGCrit.Lemma61Gen
import SGCrit.Example124
import SGCrit.Contract
import SGCrit.Thm14All

/-!
# Critical edges of Schrijver graphs

Root module. The statements of Theorem 1.1 are in `SGCrit.Spec`; Theorem 1.1 is proved in `SGCrit.Main`
(`SGCrit.colouring`, `SGCrit.critical`, `SGCrit.critical_of_SchrijverBound`); `SGCrit.Example` checks
Example 2.2.
The statements of Section 5 (Theorem 1.2, five-chromatic Schrijver graphs, and Lemma 5.1) are in `SGCrit.Spec2`;
they are proved in `SGCrit.Lemma51` (`SGCrit.lemma51`, `SGCrit.lemma51_critical`) and `SGCrit.Five`
(`SGCrit.colouring5`, `SGCrit.thm12`). The statements of Section 6 (Theorem 1.3, six-chromatic Schrijver graphs, and
the forms of Lemmas 6.1 and 6.2 that its proof uses) are in `SGCrit.Spec3`; they are proved in `SGCrit.Lemma61`
(`SGCrit.lemma61`), `SGCrit.Lemma62` (`SGCrit.lemma62`) and `SGCrit.SixE` (`SGCrit.colouring6`, `SGCrit.thm13`).
The statements added in version 4 of this Lean record (which accompanied version 3 of the note): the named inputs
from the Borsuk graph bound of [ST20, Section 4.1], are in
`SGCrit.Spec4`; Gale's lemma is proved in `SGCrit.Gale` (`SGCrit.gale_stmt`), the homomorphisms from Borsuk graphs
in `SGCrit.BorsukHom`, and the named inputs and Theorems 1.1–1.3 with the single named input `BorsukGraphBound` in
`SGCrit.FromBU` (`SGCrit.schrijver_BU`, `SGCrit.ST20_strong_BU`, `SGCrit.ST20_chromatic_BU`, `SGCrit.ST20_BU`,
`SGCrit.critical_BU`,
`SGCrit.thm12_BU`, `SGCrit.thm13_BU`).
The further statements of version 4 of this Lean record (Lemma 6.1 as stated in the note, Lemma 6.2 in general
position, and
the example in `SG(12,4)` of Section 9 of version 4 of the note, Section 7 of version 3) are in `SGCrit.Spec5`;
they are proved in `SGCrit.Lemma61Gen`
(`SGCrit.lemma61_gen`, `SGCrit.lemma61_gen_critical`), `SGCrit.Lemma62Gen` (`SGCrit.lemma62_general`,
`SGCrit.lemma62_general_critical`) and `SGCrit.Example124` (`SGCrit.example124`, `SGCrit.example124_critical`).
Versions of this Lean record and of the note: record versions 1–4 accompany versions 1–3 of the note (version 4 of
the record, whose new results are in `SGCrit.Spec4` and `SGCrit.Spec5`, accompanies version 3 of the note); record
version 5 accompanies version 4 of the note, *Critical edges of Schrijver graphs* (versions 1–3 were titled *Edges
at regular vertices of Schrijver graphs are critical*), which adds Section 7 (a contraction lemma) and Section 8
(Theorem 1.4) and moves the remarks to Section 9.
Lemma 7.1 of version 4 of the note (the contraction lemma) is stated in `SGCrit.SpecC` and proved in `SGCrit.Contract`
(`SGCrit.lemmaC`, `SGCrit.lemmaC_critical`, `SGCrit.lemmaC_BU`). Corollary 7.3 (level form) and Theorem 1.4 are
stated in `SGCrit.SpecD`; Corollary 7.3 is proved as `SGCrit.cor73` (`SGCrit.Thm14`), and the first sentence of
Theorem 1.4 for `d = 5, 6, 7` in `SGCrit.Thm14`, `SGCrit.D6Thm`, `SGCrit.D7Thm` and `SGCrit.Thm14All`
(`SGCrit.thm14_colouring_567` with no named input, `SGCrit.thm14_BU_567` with the Borsuk graph bound as the only
named input). Their finite checks (vertex lists, colouring certificates and coverage of all interlacing edges) are
checked in the kernel (`decide +kernel`, modules `SGCrit.D5.*`, `SGCrit.D6.*`, `SGCrit.D7.*`). The second sentence
of Theorem 1.4 is not formalized: for `d = 5` it is [ST20, Theorem 26], and for `d = 6, 7` it rests on LRAT proofs
checked outside Lean.
-/
