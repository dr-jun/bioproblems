import Mathlib

namespace BioProblems.Statements.ExposureHalfLifeAudit

/- PMC6598480 · Table 1, pharmacokinetics, permeability, metabolism and statistical analysis · https://pmc.ncbi.nlm.nih.gov/articles/PMC6598480/ -/
noncomputable def testF (x y a b : ℝ) := 6*(y-x)^2/(a^2+b^2)
noncomputable def tailMass (u : ℝ) :=
  1-(315/128)*(u-4*u^3/3+6*u^5/5-4*u^7/7+u^9/9)
theorem nonvacuous : testF 1.03 1.18 0.12 0.18 = 75/26 := by norm_num [testF]

end BioProblems.Statements.ExposureHalfLifeAudit
