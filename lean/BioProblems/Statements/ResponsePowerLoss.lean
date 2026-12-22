import Mathlib

namespace BioProblems.Statements.ResponsePowerLoss

/- PMC5072688 · Eqs. 3–8, Figs. 3–4, Table 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC5072688/ -/
noncomputable def term (p q : ℝ) := p*Real.log (p/q)
noncomputable def bern (p q : ℝ) := term p q + term (1-p) (1-q)
theorem nonvacuous : bern (1/2) (1/2) = 0 := by norm_num [bern,term]

end BioProblems.Statements.ResponsePowerLoss
