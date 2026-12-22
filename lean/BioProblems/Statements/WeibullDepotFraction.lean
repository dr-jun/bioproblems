import Mathlib

namespace BioProblems.Statements.WeibullDepotFraction

/- PMC12607281 · Eqs. (1)–(7), Table 1 and Results on oral bioavailability · https://pmc.ncbi.nlm.nih.gov/articles/PMC12607281/ -/
noncomputable def input (f k x : ℝ) := f*k*x
theorem nonvacuous : input (28/100) 1 1=7/25 := by norm_num [input]

end BioProblems.Statements.WeibullDepotFraction
