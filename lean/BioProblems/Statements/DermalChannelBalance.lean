import Mathlib

namespace BioProblems.Statements.DermalChannelBalance

/- PMC10718298 · Eqs. (1)–(12), Fig. 1 and Fig. 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10718298/ -/
noncomputable def outflow (a b c x : ℝ) := a*x+b*x/(c+x)
theorem nonvacuous : outflow 1 1 1 1=3/2 := by norm_num [outflow]

end BioProblems.Statements.DermalChannelBalance
