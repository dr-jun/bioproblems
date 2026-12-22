import Mathlib

namespace BioProblems.Statements.ColonySensingMoment

/- PMC8315487 · Eqs. (1)–(9), simulations and Discussion · https://pmc.ncbi.nlm.nih.gov/articles/PMC8315487/ -/
noncomputable def radial (a b x r : ℝ) := r*(a*(b+r*x)-a*(b-r*x))/2
theorem nonvacuous : radial 1 2 1 1 = 1 ∧ radial 1 2 1 2 = 4 := by
  norm_num [radial]

end BioProblems.Statements.ColonySensingMoment
