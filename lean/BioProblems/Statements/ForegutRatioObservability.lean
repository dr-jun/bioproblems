import Mathlib

namespace BioProblems.Statements.ForegutRatioObservability

/- PMC12920931 · Eqs. 1–3, 6–9, 11–16, Model inference · https://pmc.ncbi.nlm.nih.gov/articles/PMC12920931/ -/
noncomputable def rateRatio (a b g h p : ℝ) :=
  ((h*b+p*a)*(a+b)-b*(g*a+h*b))/(a+b)^2
theorem nonvacuous : rateRatio 1 1 0 0 1=1/2 ∧ rateRatio 1 1 1 (-1) 2=1/2 := by
  norm_num [rateRatio]

end BioProblems.Statements.ForegutRatioObservability
