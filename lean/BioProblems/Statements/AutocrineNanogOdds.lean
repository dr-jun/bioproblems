import Mathlib

namespace BioProblems.Statements.AutocrineNanogOdds

/- PMC4189679, thermodynamic model (1)–(14) and FGF feedback · https://pmc.ncbi.nlm.nih.gov/articles/PMC4189679/ -/
noncomputable def response (h a r f : ℝ) : ℝ := a*r*f/(h+f)
noncomputable def occ (u A B z : ℝ) : ℝ := (A+B*z)/(u+A+B*z)
theorem nonvacuous : response 1 (-1) 1 1 = -1/2 ∧ occ 1 1 1 1 = 2/3 := by
  norm_num [response,occ]

end BioProblems.Statements.AutocrineNanogOdds
