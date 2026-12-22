import Mathlib

namespace BioProblems.Statements.FluorescenceTimingDomain

/- PMC7667427 · Eqs. (1)–(10), Table 1 and Fig. 7 · https://pmc.ncbi.nlm.nih.gov/articles/PMC7667427/ -/
noncomputable def u (k a : ℝ) := 1/k^2-1/a^2
noncomputable def v (k a : ℝ) := 2/k^2-2/(k*a)
noncomputable def timing (k b : ℝ) := 10*(1+b)*Real.log (1+b/2)/(k*b)

theorem nonvacuous : u 2 1 = -3/4 ∧ v 2 1 = -1/2 ∧ u 2 1 / v 2 1 = 3/2 := by
  norm_num [u,v]

end BioProblems.Statements.FluorescenceTimingDomain
