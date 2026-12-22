import Mathlib

namespace BioProblems.Statements.NaringeninRetention

/- PMC9640469 · Eqs. (1)–(3), precipitation inhibition, permeability and in vivo exposure · https://pmc.ncbi.nlm.nih.gov/articles/PMC9640469/ -/
noncomputable def concentration (c a b t : ℝ) := c-a*(1-Real.exp (-b*t))

theorem nonvacuous : concentration 5 2 1 0 = 5 := by norm_num [concentration]

end BioProblems.Statements.NaringeninRetention
