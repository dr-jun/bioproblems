import Mathlib

namespace BioProblems.Statements.SkinCloneMetric

/- PMC6115443 · Eqs. (1)–(5), Fig. 2 and mutational frequency analysis · https://pmc.ncbi.nlm.nih.gov/articles/PMC6115443/ -/
noncomputable def discrepancy (a b : ℝ) := |a-b|/(a+b)
noncomputable def tailCount (u f h : ℝ) := u*(1/f-1/h)

theorem nonvacuous : discrepancy 1 2 = 1/3 := by norm_num [discrepancy]

end BioProblems.Statements.SkinCloneMetric
