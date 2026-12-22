import Mathlib

namespace BioProblems.Statements.StellateProfilePenalty

/- PMC3527226 · Eqs. (1)–(3), Figs. 3–4 and 7 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3527226/ -/
noncomputable def cost (u v a b z : ℝ) := u*(z-a)^2+v*(z-b)^2
theorem nonvacuous : cost 1 1 1 12 (13/2)=121/2 := by norm_num [cost]

end BioProblems.Statements.StellateProfilePenalty
