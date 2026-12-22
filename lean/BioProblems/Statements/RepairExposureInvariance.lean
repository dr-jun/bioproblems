import Mathlib

namespace BioProblems.Statements.RepairExposureInvariance

/- PMC11367615 · Eqs. (1)–(7), Simulation Conditions, Fig. 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11367615/ -/
noncomputable def normRate (f m x s d : ℝ) := ((f-d*x)*s-x*(m-d*s))/s^2
theorem nonvacuous : normRate 2 0 1 2 1 = 1 := by norm_num [normRate]

end BioProblems.Statements.RepairExposureInvariance
