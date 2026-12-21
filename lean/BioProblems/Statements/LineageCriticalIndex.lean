import Mathlib

namespace BioProblems.Statements.LineageCriticalIndex

/- PMC5189937, Fig. 2 and I_C definition, S2 Appendix B, eigenmode argument · https://doi.org/10.1371/journal.pbio.2000640 -/
def eigenHalf (x y : ℝ) : Prop := x/2+y = x/2 ∧ y/2 = y/2
theorem nonvacuous : eigenHalf 1 0 := by norm_num [eigenHalf]

end BioProblems.Statements.LineageCriticalIndex
