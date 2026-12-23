import Mathlib

namespace BioProblems.Statements.PenpulimabSurvivalOrder

/- PMC11883829 · Model structure, Tables 1–3, Fig. 5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11883829/ -/
noncomputable def survival (H : ℝ) := Real.exp (-H)
def net (q c : ℝ) := 38052*q-c

theorem nonvacuous : net 0.43 3717.72 > 0 ∧ survival 0 = 1 := by norm_num [net,survival]

end BioProblems.Statements.PenpulimabSurvivalOrder
