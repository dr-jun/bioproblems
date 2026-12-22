import Mathlib

namespace BioProblems.Statements.ClonalDoublingAudit

/- PMC6874607 · Methods Eqs. (1) and (2), Supplemental Fig. 2 reference · https://pmc.ncbi.nlm.nih.gov/articles/PMC6874607/ -/
noncomputable def published (n b t : ℝ) := n*(b*t)^2
noncomputable def population (n b t : ℝ) := n*Real.exp (Real.log 2*b*t)

theorem nonvacuous : published 2 (1/144) 144 = 2 := by norm_num [published]

end BioProblems.Statements.ClonalDoublingAudit
