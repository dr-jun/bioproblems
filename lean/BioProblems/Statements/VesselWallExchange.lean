import Mathlib

namespace BioProblems.Statements.VesselWallExchange

/- PMC13627076 · Methods, generalized vascular, captured, interstitial and immune equations · https://pmc.ncbi.nlm.nih.gov/articles/PMC13627076/ -/
noncomputable def total (i o a d x l f c : ℝ) :=
  (i-o-a+d)+(a+c*d-x)+(x-l+f)

theorem nonvacuous : total 0 0 0 1 0 0 0 1 = 2 := by norm_num [total]

end BioProblems.Statements.VesselWallExchange
