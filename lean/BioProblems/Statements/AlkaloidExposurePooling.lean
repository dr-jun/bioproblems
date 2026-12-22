import Mathlib

namespace BioProblems.Statements.AlkaloidExposurePooling

/- PMC6155683, sections 2.4 and 3.9, Eqs. (1)–(2), Tables 1, 3, 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6155683/ -/
noncomputable def exposure (A Q : ℝ) := Q/A
theorem nonvacuous : exposure 3 5=5/3 := by rfl

end BioProblems.Statements.AlkaloidExposurePooling
