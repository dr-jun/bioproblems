import Mathlib

namespace BioProblems.Statements.TumorSamplingDesign

/- PMC4830216 · Modeling approach Eq. 1, Figs. 2–3, Results and discussion · https://pmc.ncbi.nlm.nih.gov/articles/PMC4830216/ -/
noncomputable def crosses (d : ℕ) := 4*d+1
theorem nonvacuous : crosses 4=17 ∧ (27-2*4:ℕ)^2=361 := by norm_num [crosses]

end BioProblems.Statements.TumorSamplingDesign
