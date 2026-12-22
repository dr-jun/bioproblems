import Mathlib

namespace BioProblems.Statements.AllometricExposureCheck

/- PMC10925492 · Final population pharmacokinetic model, CL/F and V/F, simulations · https://pmc.ncbi.nlm.nih.gov/articles/PMC10925492/ -/
noncomputable def clAri (u z : ℝ) := 27.6*u^3*(1-0.392*z)
noncomputable def volAri (u : ℝ) := 854*u^4
theorem nonvacuous : clAri 1 0 = 27.6 ∧ clAri 1 1 = 16.7808 := by norm_num [clAri]

end BioProblems.Statements.AllometricExposureCheck
