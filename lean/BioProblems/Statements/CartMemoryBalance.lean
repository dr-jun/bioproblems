import Mathlib

namespace BioProblems.Statements.CartMemoryBalance

/- PMC6662387, CTS-12-343-s001.docx, supplementary equations (1)–(9), especially (5),(7) · https://pmc.ncbi.nlm.nih.gov/articles/PMC6662387/ -/
noncomputable def leak (a f E M : ℝ) := -a*E*(1-f)+a*M*(1-f)
theorem nonvacuous : leak 1 (1/2) 2 0 = -1 := by norm_num [leak]

end BioProblems.Statements.CartMemoryBalance
