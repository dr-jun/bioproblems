import Mathlib

namespace BioProblems.Statements.TrialWindowProduct

/- PMC12572394 · §§2.1–2.2 rate definitions, Fig. 2a–b and Source Data · https://pmc.ncbi.nlm.nih.gov/articles/PMC12572394/ -/
noncomputable def rate (s f : ℝ) := s/(s+f)
theorem nonvacuous : rate 1 1 = 1/2 ∧ rate 2 0=1 ∧ rate 0 2=0 := by
  norm_num [rate]

end BioProblems.Statements.TrialWindowProduct
