import Mathlib

namespace BioProblems.Statements.AtenololReleaseTransform

/- PMC9947108 · Eqs. (1)–(15), Appendix A · https://pmc.ncbi.nlm.nih.gov/articles/PMC9947108/ -/
noncomputable def release (a z : ℝ) := 1-Real.exp (-(a*z))
noncomputable def transformed (q r d k w : ℝ) := w/(q+r+d*k^2)
theorem nonvacuous : release (5/3) 0 = 0 ∧ transformed 1 1 2 0 1 = 1/2 := by
  norm_num [release,transformed]

end BioProblems.Statements.AtenololReleaseTransform
