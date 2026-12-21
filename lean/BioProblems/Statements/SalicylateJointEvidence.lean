import Mathlib

namespace BioProblems.Statements.SalicylateJointEvidence

/- PMC4905731 · Eqs. 6–14, 19–21, Fig. 2 and Tables 2, 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4905731/ -/
noncomputable def rate (v k x : ℝ) := v*x/(k+x)
theorem nonvacuous : rate 2 1 1=rate 3 2 1 ∧ rate 2 1 2≠rate 3 2 2 := by norm_num [rate]

end BioProblems.Statements.SalicylateJointEvidence
