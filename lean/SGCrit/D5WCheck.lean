import SGCrit.D5WGen
import SGCrit.D5WSteps

/-!
# The `d = 5` witness: the refutation, checked in the kernel

`cnf_unsat`: no assignment of the variables satisfies all clauses of `cnf`. The refutation `steps` is checked by the
checker `run` of `SGCrit.Rup`, evaluated in the kernel (`decide +kernel`).
-/

namespace SGCrit.D5W

open SGCrit.RUP

theorem cnf_nz : cnf.all (fun c => c.all (fun l => l != 0)) = true := by
  decide +kernel

theorem steps_nz : stepsNZ steps = true := by
  decide +kernel

theorem cnf_run : run (numbered cnf) steps = true := by
  decide +kernel

/-- No assignment satisfies all clauses of `cnf`. -/
theorem cnf_unsat (a : ℕ → Bool) : ¬ ∀ c ∈ cnf, clauseTrue a c = true :=
  unsat_of_run cnf steps cnf_nz steps_nz cnf_run a

end SGCrit.D5W
