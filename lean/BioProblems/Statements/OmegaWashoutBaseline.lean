import Mathlib

namespace BioProblems.Statements.OmegaWashoutBaseline

/- PMC6785383 · Appendix (A1)–(A3), Fig. 2 and Table 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6785383/ -/
noncomputable def excess (k t : ℝ) := Real.exp (-k*t)
theorem nonvacuous : ∃ k t : ℝ, k > 0 ∧ t > 0 ∧ k*t=Real.log 2 := by
  refine ⟨2,Real.log 2/2,by norm_num,?_,by ring⟩
  exact div_pos (Real.log_pos (by norm_num)) (by norm_num)

end BioProblems.Statements.OmegaWashoutBaseline
