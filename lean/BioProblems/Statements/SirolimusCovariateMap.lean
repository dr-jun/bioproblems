import Mathlib

namespace BioProblems.Statements.SirolimusCovariateMap

/- PMC7388097, Eq. (5), Table 3 and Figs. 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC7388097/ -/
noncomputable def logEffect (x y u : ℝ) := -8*x/25+y/2+u
theorem nonvacuous : logEffect 25 16 0=0 := by norm_num [logEffect]

end BioProblems.Statements.SirolimusCovariateMap
