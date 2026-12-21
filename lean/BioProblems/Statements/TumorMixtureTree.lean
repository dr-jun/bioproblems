import Mathlib

namespace BioProblems.Statements.TumorMixtureTree

/- PPMDP, U, MSAC, MSSC, combinatorial characterization, Appendix thm3 · https://arxiv.org/abs/1604.02605 -/
def massLeft (parent children : ℝ) := parent - children

theorem nonvacuous : massLeft 1 (1/3+2/3) = 0 := by norm_num [massLeft]

end BioProblems.Statements.TumorMixtureTree
