import Mathlib

namespace BioProblems.Statements.AdalimumabDepotConvolution

/- PMC13592724 · Eqs. (1)–(5) and downstream plasma cell equations · https://pmc.ncbi.nlm.nih.gov/articles/PMC13592724/ -/
noncomputable def response (p P Q d A : ℝ) := p*(P+Q)-d*A
theorem nonvacuous : response 1 1 2 1 1 = 2 ∧ response 1 2 1 1 1 = 2 := by norm_num [response]

end BioProblems.Statements.AdalimumabDepotConvolution
