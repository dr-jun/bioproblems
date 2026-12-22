import Mathlib

namespace BioProblems.Statements.SilverUptakeResolution

/- PMC3771750 · Eqs. [1]–[4], Fig. 4A and Discussion · https://pmc.ncbi.nlm.nih.gov/articles/PMC3771750/ -/
noncomputable def uptake (a b c x : ℝ) := a*x^2+b*x+c
theorem nonvacuous : uptake 1 1 1 15 > 0 ∧ (15:ℝ)<150 := by norm_num [uptake]

end BioProblems.Statements.SilverUptakeResolution
