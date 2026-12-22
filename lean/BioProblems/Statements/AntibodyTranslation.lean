import Mathlib

namespace BioProblems.Statements.AntibodyTranslation

/- PMC13231417 · Eq. (1), translation system, Translational Model Parameters and Model Prediction vs. Observed Data tables -/
noncomputable def exposure (M b k d : ℝ) := b*M/(k*d)
theorem nonvacuous : exposure 1 2 1 1 = 2 ∧ exposure 1 2 2 1 = 1 := by
  norm_num [exposure]

end BioProblems.Statements.AntibodyTranslation
