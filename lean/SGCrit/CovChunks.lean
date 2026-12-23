import SGCrit.RotMask

/-!
# Splitting a coverage check into chunks

The coverage check `covAllR` runs over the first ends `a ∈ As`; for large vertex lists they are split
into chunks of `As`, each checked in the kernel on its own.
-/

namespace SGCrit

theorem covAllR_append (n : ℕ) (A B Bs : List ℕ) (small reg : Bool) (keys : List (ℕ × ℕ)) :
    covAllR n (A ++ B) Bs small reg keys = (covAllR n A Bs small reg keys && covAllR n B Bs small reg keys) := by
  simp [covAllR, List.all_append]

end SGCrit
