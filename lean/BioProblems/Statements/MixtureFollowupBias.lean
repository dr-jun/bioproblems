import Mathlib

namespace BioProblems.Statements.MixtureFollowupBias

/- PMC8738626 · Seven scenarios, 30-year restricted mean, Discussion exponential fit · https://pmc.ncbi.nlm.nih.gov/articles/PMC8738626/ -/
noncomputable def events (p u v : ℝ) := p*(1-u)+(1-p)*(1-v)
noncomputable def exposure (p y z u v : ℝ) := p*(1-u)/y+(1-p)*(1-v)/z
theorem nonvacuous : events (1/2) (1/2) (1/4)/exposure (1/2) 1 2 (1/2) (1/4) = 10/7 := by
  norm_num [events,exposure]

end BioProblems.Statements.MixtureFollowupBias
