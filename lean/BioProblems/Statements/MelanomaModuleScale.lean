import Mathlib

namespace BioProblems.Statements.MelanomaModuleScale

/- PMC7900178 · Methods, MEGENA multiscale clustering, Eq. (1) · https://pmc.ncbi.nlm.nih.gov/articles/PMC7900178/ -/
noncomputable def logScore (dist size α : ℝ) := Real.log dist - α * Real.log (Real.log size)

theorem nonvacuous : logScore 1 3 0 = 0 := by simp [logScore]

end BioProblems.Statements.MelanomaModuleScale
