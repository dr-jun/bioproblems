import Mathlib

namespace BioProblems.Statements.ThermalCombinationIndex

/- PMC9138677 · Methods (1), CI and DRI classification, Figs. 6–7 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9138677/ -/
def printed (c : ℝ) := 9/10 < c ∧ 11/10 < c
theorem nonvacuous : printed (6/5) ∧ ¬ printed 1 := by norm_num [printed]

end BioProblems.Statements.ThermalCombinationIndex
