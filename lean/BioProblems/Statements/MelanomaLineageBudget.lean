import Mathlib

namespace BioProblems.Statements.MelanomaLineageBudget

/- arXiv:1806.06644, The model, Eq2–Eq6 and Fig 4 · https://arxiv.org/abs/1806.06644 -/
noncomputable def printed (r p s a : ℝ) : ℝ := r*(1-p)*(1-a)-r*s*(1-a)
noncomputable def source (r p c a : ℝ) : ℝ := r*(1-p)*c*(1-a)
theorem nonvacuous : printed 1 (1/2) 0 0 = 1/2 ∧ source 1 (1/2) 0 0 = 0 := by
  norm_num [printed, source]

end BioProblems.Statements.MelanomaLineageBudget
