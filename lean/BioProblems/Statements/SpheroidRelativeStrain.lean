import Mathlib

namespace BioProblems.Statements.SpheroidRelativeStrain

/- PMC10183055 · Calculation of λ, Dev and ΔDev, mechanical comparisons · https://pmc.ncbi.nlm.nih.gov/articles/PMC10183055/ -/
noncomputable def dev (obs pred : ℝ) := 100 * (obs-pred)/|pred|
noncomputable def strainRatio (u r v : ℝ) := ((v-u)/20)/(u/r)
theorem nonvacuous : strainRatio 1 40 2=2 ∧ dev (-1) (-2)=50 := by
  norm_num [strainRatio,dev]

end BioProblems.Statements.SpheroidRelativeStrain
