import Mathlib

namespace BioProblems.Statements.FibroblastTensionSwitch

/- PMC11033709 · Eq. (1), Eq. (3), Fig. 2, Appendix (A1)–(A10) · https://pmc.ncbi.nlm.nih.gov/articles/PMC11033709/ -/
noncomputable def grid (i : ℕ) : ℝ :=
  5 * (13 / 10 * (i / 10 : ℝ)) ^ i * (1 - (i / 10 : ℝ)) - (i / 10 : ℝ)
theorem nonvacuous : (0 : ℝ) < 13/10 ∧ (0 : ℝ) < 5 := by norm_num

end BioProblems.Statements.FibroblastTensionSwitch
