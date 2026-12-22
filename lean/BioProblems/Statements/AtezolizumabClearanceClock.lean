import Mathlib

namespace BioProblems.Statements.AtezolizumabClearanceClock

/- PMC10681534 · PK Methods, time-varying CL, Results Table 2, Figs. 1–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10681534/ -/
noncomputable def clr (c a x h : ℝ) := c*Real.exp (-(a*x/(h+x)))
theorem nonvacuous : clr 1 2 0 1=1 ∧ (3966:ℝ)/100>6 := by norm_num [clr]

end BioProblems.Statements.AtezolizumabClearanceClock
