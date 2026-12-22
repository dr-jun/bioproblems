import Mathlib

namespace BioProblems.Statements.ParticleSurvivalPooling

/- PMC6615091 · Clonogenic survival assays, Results on survival and double-strand break repair · https://pmc.ncbi.nlm.nih.gov/articles/PMC6615091/ -/
noncomputable def sf (t p c q : ℝ) := (t/p)/(c/q)
theorem nonvacuous : sf 1 4 2 4 = 1/2 := by norm_num [sf]

end BioProblems.Statements.ParticleSurvivalPooling
