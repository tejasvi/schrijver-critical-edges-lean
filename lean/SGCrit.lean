import SGCrit.Main
import SGCrit.Example
import SGCrit.Five
import SGCrit.SixE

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
-/
