import Mathlib

namespace BioProblems.Statements.BloodCloneSelection

/- PMC9177428, Supplementary Information pp. 14–15, rsimpop birth–death rates and logistic law · https://doi.org/10.1038/s41586-022-04786-y -/
noncomputable def share (u Z : ℝ → ℝ) (t : ℝ) := u t / Z t

theorem nonvacuous : share (fun t => Real.exp t) (fun t => Real.exp t+1) 0 = 1/2 := by
  norm_num [share]

end BioProblems.Statements.BloodCloneSelection
