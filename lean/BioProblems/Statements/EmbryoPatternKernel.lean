import Mathlib

namespace BioProblems.Statements.EmbryoPatternKernel

/- PMC7529768, Eqs. 1–4, Figs. 4 and 6, T+ and T− pattern distances · https://doi.org/10.1038/s41598-020-73228-4 -/
noncomputable def score (x y u v : ℝ) := |x-u|+|y-v|
theorem nonvacuous : score 1 0 0 1=2 := by norm_num [score]

end BioProblems.Statements.EmbryoPatternKernel
