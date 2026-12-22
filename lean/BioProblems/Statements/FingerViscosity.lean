import Mathlib

namespace BioProblems.Statements.FingerViscosity

/- 2508.01046 · LaTeX continuum_eom, continuum_spatial_vcor and relative_roughness -/
noncomputable def lengthGroups (b m t k e z : ℝ) :=
  (((b+m)*t+k+e)/z,(k+e)/z,(m*t+e)/z,e/z)
theorem nonvacuous : lengthGroups 2 1 1 2 1 1 = (6,3,2,1) := by norm_num [lengthGroups]

end BioProblems.Statements.FingerViscosity
