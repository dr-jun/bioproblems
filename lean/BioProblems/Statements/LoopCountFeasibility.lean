import Mathlib

namespace BioProblems.Statements.LoopCountFeasibility

/- PMC7496221 · 3DeFDR-5C, Fig. 2–4, Eqs. (1)–(7), Methods variance estimation · https://pmc.ncbi.nlm.nih.gov/articles/PMC7496221/ -/
noncomputable def blend (m a v : ℝ) := (a*m^2+m+v)/2
theorem nonvacuous : blend 1 (1/4) 0 = 5/8 := by norm_num [blend]

end BioProblems.Statements.LoopCountFeasibility
