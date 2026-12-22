import Mathlib

namespace BioProblems.Statements.RegulatorScaleOrbit

/- PMC2832896, equation (5), spline reconstruction and training, publisher PDF · https://pmc.ncbi.nlm.nih.gov/articles/PMC2832896/ -/
noncomputable def act (k K p : ℝ) : ℝ := k*p^4/(K^4+p^4)
noncomputable def rep (k K p : ℝ) : ℝ := k/(K^4+p^4)
theorem nonvacuous : act 1 1 1 = 1/2 ∧ rep 1 1 1 = 1/2 := by norm_num [act,rep]

end BioProblems.Statements.RegulatorScaleOrbit
