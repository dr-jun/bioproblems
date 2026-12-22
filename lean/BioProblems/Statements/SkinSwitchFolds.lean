import Mathlib

namespace BioProblems.Statements.SkinSwitchFolds

/- PMC12176289, reduced model (1)–(3), Figs. 3–4, Methods · https://pmc.ncbi.nlm.nih.gov/articles/PMC12176289/ -/
noncomputable def hill (x : ℝ) : ℝ := 10*x^3 / ((27/20)^3+x^3)
noncomputable def skinR (x C F : ℝ) : ℝ := C+F+hill x-(4+C/2)*x
theorem nonvacuous : skinR 0 1 0 > 0 ∧ skinR 2 1 0 < 0 := by
  norm_num [skinR,hill]

end BioProblems.Statements.SkinSwitchFolds
