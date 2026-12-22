import Mathlib

namespace BioProblems.Statements.RampStressSpheroid

/- PMC11874651 · Fig. 2, Eqs. (1)–(9), Statistical Analysis · https://pmc.ncbi.nlm.nih.gov/articles/PMC11874651/ -/
noncomputable def rate (p r E A H J t z τ : ℝ) :=
  r/E+(p+r*t)/J+(p*A/(E*(E+A))-r*H/E^2)*z/τ
theorem nonvacuous : rate 1 2 1 1 1 2 0 1 2 = 7/4 := by norm_num [rate]

end BioProblems.Statements.RampStressSpheroid
