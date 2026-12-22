import Mathlib

namespace BioProblems.Statements.RareTrialJointTail

/- PMC7789189 · Bayesian disease progression model, formulas a–c, Figs. 2–4 and Sample size computation · https://pmc.ncbi.nlm.nih.gov/articles/PMC7789189/ -/
noncomputable def productTail (q l : ℝ) := q*(1+l+l^2/2)
noncomputable def visit (x : ℝ) := 1/(1+Real.exp (-x))
theorem nonvacuous : visit 0=1/2 ∧ productTail (1/100) 4=13/100 := by
  norm_num [visit,productTail]

end BioProblems.Statements.RareTrialJointTail
