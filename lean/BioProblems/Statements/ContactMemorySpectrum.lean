import Mathlib

namespace BioProblems.Statements.ContactMemorySpectrum

/- arXiv:1701.01225v1 · Two-state heading model, corr_francois, corr_params and inequalities · https://arxiv.org/abs/1701.01225v1 -/
noncomputable def poly (a b u v z : ℝ) :=
  z^2-(u+v+a+b)*z+u*v+u*b+v*a
theorem nonvacuous : poly 1 1 2 1 (3/2) < 0 := by norm_num [poly]

end BioProblems.Statements.ContactMemorySpectrum
