import Mathlib

namespace BioProblems.Statements.SurvivalMonthCoherence

/- PMC9503480 · Sections 2–3, phase I and II, Eqs. (1)–(8) · https://pmc.ncbi.nlm.nih.gov/articles/PMC9503480/ -/
noncomputable def moment (a b c d e f : ℝ) :=
  6*(a-b)+12*(b-c)+18*(c-d)+24*(d-e)+30*(e-f)
theorem nonvacuous : moment 1 1 0 0 0 0 = 12 := by norm_num [moment]

end BioProblems.Statements.SurvivalMonthCoherence
