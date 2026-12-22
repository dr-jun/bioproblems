import Mathlib

namespace BioProblems.Statements.TurnoverLagResolution

/- PMC9931437 · Eqs. (1)–(7), Fig. 1, copeptin and aldosterone turnover models · https://pmc.ncbi.nlm.nih.gov/articles/PMC9931437/ -/
noncomputable def response (a b u v : ℝ) := 1-(b*u-a*v)/(b-a)
theorem nonvacuous : response 1 2 1 1 = 0 := by norm_num [response]

end BioProblems.Statements.TurnoverLagResolution
