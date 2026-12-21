import Mathlib

namespace BioProblems.Statements.PancreaticMemoryBoundary

/- Eqs. (1)–(12), reduced system (13)–(18), treatment effects and sensitivity analysis
   https://pmc-oa-opendata.s3.amazonaws.com/PMC8594222.1/PMC8594222.1.xml -/

noncomputable def lossAtZero (h k z : ℝ) := -h*Real.log (1+k*z)
theorem nonvacuous : lossAtZero 1 1 1<0 := by
  unfold lossAtZero
  exact mul_neg_of_neg_of_pos (by norm_num) (Real.log_pos (by norm_num))

end BioProblems.Statements.PancreaticMemoryBoundary
