import Mathlib

namespace BioProblems.Statements.OvarianReceptorReadouts

/- PMC13195835 · Methods, H-score, migration speed, wound closure and nuclear GR ratio · https://pmc.ncbi.nlm.nih.gov/articles/PMC13195835/ -/
noncomputable def step (x y : ℝ) := Real.sqrt (x^2+y^2)
noncomputable def printed (x y : ℝ) := Real.sqrt (x^2*y^2)
noncomputable def ratio (u t a b : ℝ) := (u/a)/((t-u)/(b-a))
theorem nonvacuous : step 3 0=3 ∧ printed 3 0=0 ∧ ratio 6 14 2 6=3/2 := by
  norm_num [step,printed,ratio]

end BioProblems.Statements.OvarianReceptorReadouts
