import Mathlib

namespace BioProblems.Statements.EpitheliumCalciumSpectrum

/- arXiv:1901.07016, nondimensional Atri system, analysis of 3D model, matrices M₁ and M₂, Hill tension, Appendix Table 1 · https://arxiv.org/abs/1901.07016 -/
noncomputable def detPair (a l t j k : ℝ) := -a-l*t-j*k
theorem nonvacuous : detPair 1 0 0 2 (-1)=1 := by norm_num [detPair]

end BioProblems.Statements.EpitheliumCalciumSpectrum
