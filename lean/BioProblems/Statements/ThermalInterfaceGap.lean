import Mathlib

namespace BioProblems.Statements.ThermalInterfaceGap

/- PMC2871336 · §2 equations (1)–(4), Fig. 1, calibration and (9)–(11) · https://pmc.ncbi.nlm.nih.gov/articles/PMC2871336/ -/
noncomputable def balance (k w grad curvature c u : ℝ) := -k*curvature-grad+w*c*u
theorem nonvacuous : balance 1 1 0 1 1 2 = balance 3 2 0 1 1 2 ∧ (1:ℝ) ≠ 3 := by
  norm_num [balance]

end BioProblems.Statements.ThermalInterfaceGap
