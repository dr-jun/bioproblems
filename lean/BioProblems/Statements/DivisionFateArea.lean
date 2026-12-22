import Mathlib

namespace BioProblems.Statements.DivisionFateArea

/- arXiv 2606.16803, Main Text, Table 1, Fig. 2, Appendices B–G especially E and F · https://arxiv.org/abs/2606.16803 -/
noncomputable def std (a b x : ℝ) := x+(a-b)*(1-x)/(a-1)
noncomputable def moving (a t : ℝ) := Real.log 2*Real.exp t-a*t
noncomputable def cycle (a x : ℝ) := (x+a*Real.log 2)/2
theorem nonvacuous : std 4 3 (4/5) = 13/15 ∧ 4/5 < (5:ℝ)/6 ∧ (5:ℝ)/6 < 13/15 := by
  norm_num [std]

end BioProblems.Statements.DivisionFateArea
