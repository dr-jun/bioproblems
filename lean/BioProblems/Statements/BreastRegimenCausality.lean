import Mathlib

namespace BioProblems.Statements.BreastRegimenCausality

/- PMC12102339, equations (2)–(3), (9)–(16), Figs. 5–8 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12102339/ -/
noncomputable def printed (c β lag : ℝ) := c * Real.exp (-β * lag * (if lag < 0 then 0 else 1))
noncomputable def causal (c β lag : ℝ) := if lag < 0 then 0 else c*Real.exp (-β*lag)
theorem nonvacuous : printed 1 1 (-1) = 1 ∧ causal 1 1 (-1) = 0 := by
  norm_num [printed,causal]

end BioProblems.Statements.BreastRegimenCausality
