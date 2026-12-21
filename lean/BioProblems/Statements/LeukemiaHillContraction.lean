import Mathlib

namespace BioProblems.Statements.LeukemiaHillContraction

/- PMC11003984 · Network selection Eq. 1, regulatory kinetics Eqs. 2–3, perturbation score Eq. 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11003984/ -/
noncomputable def den (t z : ℝ) := (1+z)*(1+t^2*z)
theorem nonvacuous : den 2 (1/2)= (1/2)*(1+2)^2 := by norm_num [den]

end BioProblems.Statements.LeukemiaHillContraction
