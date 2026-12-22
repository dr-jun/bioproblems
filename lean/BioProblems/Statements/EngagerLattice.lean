import Mathlib

namespace BioProblems.Statements.EngagerLattice

/- PMC7293198, 12248_2020_450_MOESM1_ESM.docx, supplementary equations (1)–(12) · https://pmc.ncbi.nlm.nih.gov/articles/PMC7293198/ -/
noncomputable def boundShare (a b x : ℝ) := b*x^2/(1+a*x+b*x^2)
theorem nonvacuous : boundShare 2 1 1=1/4 := by norm_num [boundShare]

end BioProblems.Statements.EngagerLattice
