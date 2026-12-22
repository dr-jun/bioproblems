import Mathlib

namespace BioProblems.Statements.SclerostinTurnoverAudit

/- PMC4592532 · Tables 1–3, Eqs. (2)–(7), Discussion and Fig. 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4592532/ -/
noncomputable def stim (e h r : ℝ) := 1+e*r/(h+r)
noncomputable def pulse (a b c x : ℝ) := b*(a*x+(1-a)*c)+(1-b)
theorem nonvacuous : stim 1 1 1=3/2 ∧ pulse (1/2) (1/2) 0 1=3/4 := by
  norm_num [stim,pulse]

end BioProblems.Statements.SclerostinTurnoverAudit
