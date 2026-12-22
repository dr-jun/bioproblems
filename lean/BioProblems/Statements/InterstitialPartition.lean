import Mathlib

namespace BioProblems.Statements.InterstitialPartition

/- PMC13749016 · Eqs. (1)–(3), excluded volume and diffusion · https://pmc.ncbi.nlm.nih.gov/articles/PMC13749016/ -/
noncomputable def loss (f r h : ℝ) := f*(1+h/r)^2
noncomputable def drag (g r h : ℝ) := Real.pi*((r+h)/(g+2*r))^2
theorem nonvacuous : loss 1 1 1 = loss (16/9) 2 1 := by norm_num [loss]

end BioProblems.Statements.InterstitialPartition
