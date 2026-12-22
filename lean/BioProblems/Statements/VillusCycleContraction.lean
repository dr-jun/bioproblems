import Mathlib

namespace BioProblems.Statements.VillusCycleContraction

/- PMC11468757, eq. (1), Fig. 2B, Table 2, In-Silico Modeling · https://pmc.ncbi.nlm.nih.gov/articles/PMC11468757/ -/
noncomputable def keepEnergy (a b c x y z : ℝ) : ℝ := a*x^2+b*y^2+c*z^2
theorem nonvacuous : keepEnergy 1 2 1 1 1 1=4 := by norm_num [keepEnergy]

end BioProblems.Statements.VillusCycleContraction
