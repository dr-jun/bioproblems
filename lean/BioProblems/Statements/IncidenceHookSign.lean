import Mathlib

namespace BioProblems.Statements.IncidenceHookSign

/- PMC12676425, Eqs. 1–7, Section 6, Propositions 6.1, 6.4 and 6.5 · https://pubmed.ncbi.nlm.nih.gov/41356066/ -/
noncomputable def coef (a b m x y : ℝ) := a*(2*x-1)-b-m*(1-y)
theorem nonvacuous : coef 0 1 (1/4) (9/10) (1/2) = -9/8 := by norm_num [coef]

end BioProblems.Statements.IncidenceHookSign
