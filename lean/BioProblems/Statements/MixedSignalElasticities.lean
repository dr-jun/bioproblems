import Mathlib

namespace BioProblems.Statements.MixedSignalElasticities

/- PMC3914444 · Equations (1)–(5), Fig. 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3914444/ -/
noncomputable def elastic (x p : ℝ) := x/(x+p)
theorem nonvacuous : elastic 1 2=1/3 ∧ elastic 2 1=2/3 := by norm_num [elastic]

end BioProblems.Statements.MixedSignalElasticities
