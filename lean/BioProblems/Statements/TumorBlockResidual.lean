import Mathlib

namespace BioProblems.Statements.TumorBlockResidual

/- PMC8277490 · Model architecture, Eqs. (1)–(2), subdomain conditions, Table 1, Figs. 4–7 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8277490/ -/
noncomputable def res (n m r s : ℝ) := (n*r+m*s)/(n+m)
theorem nonvacuous : res 1 3 4 0=1 ∧ res 1 1 1 9=5 := by norm_num [res]

end BioProblems.Statements.TumorBlockResidual
