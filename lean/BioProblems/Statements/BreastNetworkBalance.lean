import Mathlib

namespace BioProblems.Statements.BreastNetworkBalance

/- PMC10645512, Methods, influence matrix, team strength, RACIPE and BC · https://pmc.ncbi.nlm.nih.gov/articles/PMC10645512/ -/
noncomputable def ratioWalk (p m : ℝ) : ℝ := (p-m)/(p+m)
theorem nonvacuous : ratioWalk 1 1=0 ∧ ratioWalk 1 0=1 := by norm_num [ratioWalk]

end BioProblems.Statements.BreastNetworkBalance
