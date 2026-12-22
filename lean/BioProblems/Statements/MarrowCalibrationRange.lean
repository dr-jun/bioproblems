import Mathlib

namespace BioProblems.Statements.MarrowCalibrationRange

/- PMC8770570 · Fig. 3, Supplementary Fig. 13, calibration and depth correction (1)–(6) · https://pmc.ncbi.nlm.nih.gov/articles/PMC8770570/ -/
noncomputable def calcium (K a b r : ℝ) := K*(r-a)/(b-r)
theorem nonvacuous : calcium 1 0 1 (1/2)=1 ∧ calcium 1 0 1 (9/10)=9 := by
  norm_num [calcium]

end BioProblems.Statements.MarrowCalibrationRange
