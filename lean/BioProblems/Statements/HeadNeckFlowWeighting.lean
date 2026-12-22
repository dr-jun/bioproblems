import Mathlib

namespace BioProblems.Statements.HeadNeckFlowWeighting

/- PMC3377928 · Eqs. (1)–(3), Figs. 4–7, Results · https://pmc.ncbi.nlm.nih.gov/articles/PMC3377928/ -/
noncomputable def mixed (q r f g : ℝ) := (q*f+r*g)/(q+r)
theorem nonvacuous : mixed 2 1 (3/10) (1/2) = 11/30 := by norm_num [mixed]

end BioProblems.Statements.HeadNeckFlowWeighting
