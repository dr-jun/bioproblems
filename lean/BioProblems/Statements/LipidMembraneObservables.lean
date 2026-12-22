import Mathlib

namespace BioProblems.Statements.LipidMembraneObservables

/- PMC10641833 · Molecular dynamics observables (1)–(7) · https://pmc.ncbi.nlm.nih.gov/articles/PMC10641833/ -/
noncomputable def surface (z p q r : ℝ) := z*(p-(q+r)/2)
noncomputable def estimate (s t : ℝ) := s/(4*t)
theorem nonvacuous : surface 2 4 3 1 = 4 ∧ estimate 12 3=1 := by
  norm_num [surface,estimate]

end BioProblems.Statements.LipidMembraneObservables
