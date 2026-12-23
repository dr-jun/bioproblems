import Mathlib

namespace BioProblems.Statements.BiliaryInternationalGrid

/- PMC12375827 · Cost inputs, Table 2, Section 3.3, Fig. 4, Supplementary Table S5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12375827/ -/
def wins (w x : ℝ) := x < w

theorem nonvacuous : wins 229044 153143.68 ∧ ¬ wins 229044 258864.20 := by
  norm_num [wins]

end BioProblems.Statements.BiliaryInternationalGrid
