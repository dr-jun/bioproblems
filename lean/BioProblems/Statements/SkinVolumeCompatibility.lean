import Mathlib

namespace BioProblems.Statements.SkinVolumeCompatibility

/- PMC11336155 · Macro-scale and mechanical data analysis, Micro-scale data analysis, Fig. 1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11336155/ -/
noncomputable def green (x : ℝ) := (x^2-1)/2
theorem nonvacuous : green 2=3/2 ∧ green 1=0 := by norm_num [green]

end BioProblems.Statements.SkinVolumeCompatibility
