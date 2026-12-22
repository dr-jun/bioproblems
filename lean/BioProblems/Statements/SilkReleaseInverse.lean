import Mathlib

namespace BioProblems.Statements.SilkReleaseInverse

/- PMC8102429 · Measurement of drug release profiles (1)–(3), Fig. 5a–j · https://pmc.ncbi.nlm.nih.gov/articles/PMC8102429/ -/
noncomputable def releaseFrac (a b t : ℝ) := 1-Real.exp (-(a*t+b))
noncomputable def duration (a b : ℝ) := (Real.log 10-b)/a

theorem nonvacuous : 0 < duration 1 0 ∧ releaseFrac 1 0 0 = 0 := by
  simp [duration, releaseFrac, Real.log_pos (by norm_num : (1:ℝ) < 10)]

end BioProblems.Statements.SilkReleaseInverse
