import Mathlib

namespace BioProblems.Statements.P53PulseDecoder

/- PMC6761572 · Fig. 3 and delayed Hill transcription model in Methods · https://pmc.ncbi.nlm.nih.gov/articles/PMC6761572/ -/
noncomputable def bracket (a b x : ℝ) := 95*x^15+135*b*x-40*a
theorem nonvacuous : bracket 1 1 0 < 0 ∧ 0 < bracket 1 1 1 := by norm_num [bracket]

end BioProblems.Statements.P53PulseDecoder
