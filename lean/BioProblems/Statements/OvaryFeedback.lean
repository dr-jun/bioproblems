import Mathlib

namespace BioProblems.Statements.OvaryFeedback

/- PMC4278842, Model equations 1–11 and Fig 3 · https://doi.org/10.1371/journal.pone.0116050 -/
noncomputable def response (v L B x : ℝ) := v/(L+x/B)
theorem nonvacuous : response 1 1 1 1 = 1/2 := by norm_num [response]

end BioProblems.Statements.OvaryFeedback
