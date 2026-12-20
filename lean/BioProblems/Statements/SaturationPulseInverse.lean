import Mathlib

namespace BioProblems.Statements.SaturationPulseInverse

/- Sunassee et al., (1), fraction update immediately after (1), alpha/beta constraint, (2) and Bayesian fitting.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC7081883.1/PMC7081883.1.xml -/

noncomputable def Loss (g m x : ℝ) := g-m*x
noncomputable def Jump (K g x : ℝ) := x-g*x*(1-x/K)

theorem nonvacuous : Jump 2 (1/2) 1 = 3/4 := by norm_num [Jump]

end BioProblems.Statements.SaturationPulseInverse
