import Mathlib

namespace BioProblems.Statements.TumorSignalBalance

/- PMC3930754 · Eqs. 1–6, Fig. 3 and tissue model · https://pmc.ncbi.nlm.nih.gov/articles/PMC3930754/ -/
noncomputable def direct (A d q z : ℝ) := A/z-d*z-q
noncomputable def binding (k b r : ℝ) := -k*b*r

theorem nonvacuous : direct 2 1 1 1 = 0 := by norm_num [direct]

end BioProblems.Statements.TumorSignalBalance
