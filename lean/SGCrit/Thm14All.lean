import SGCrit.D6Thm
import SGCrit.D7Thm

/-!
# Theorem 1.4 of the note (version 4), first sentence, for `d = 5, 6, 7`

`thm14_BU_567`: with the Borsuk graph bound as the only named input, for `d ∈ {5, 6, 7}` and every `k > ⌊d/2⌋`, an
edge of `SG(2k+d,k)` is critical if and only if it is interlacing. `thm14_colouring_567`: the colouring part, with no
named input.
-/

namespace SGCrit

/-- Theorem 1.4, colouring part (the "if" direction), for `d = 5, 6, 7` (with no named input). -/
theorem thm14_colouring_567 :
    stmt_thm14_colouring 5 ∧ stmt_thm14_colouring 6 ∧ stmt_thm14_colouring 7 :=
  ⟨thm14_colouring_5, thm14_colouring_6, thm14_colouring_7⟩

/-- Theorem 1.4, first sentence, for `d = 5, 6, 7`, with the Borsuk graph bound as the only named input. -/
theorem thm14_BU_567 : stmt_thm14_BU 5 ∧ stmt_thm14_BU 6 ∧ stmt_thm14_BU 7 :=
  ⟨thm14_BU_5, thm14_BU_6, thm14_BU_7⟩

end SGCrit
