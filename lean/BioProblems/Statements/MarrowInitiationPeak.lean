import Mathlib

namespace BioProblems.Statements.MarrowInitiationPeak

/- PMC7902600 · Eqs. 1–12, healthy and initiated stem cell compartments · https://pmc.ncbi.nlm.nih.gov/articles/PMC7902600/ -/
noncomputable def initiated (s u : ℝ) := s-s*u
theorem nonvacuous : initiated (1/2) (1/4)=3/8 := by norm_num [initiated]

end BioProblems.Statements.MarrowInitiationPeak
