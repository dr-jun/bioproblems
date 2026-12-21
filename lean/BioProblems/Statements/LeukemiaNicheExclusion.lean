import Mathlib

namespace BioProblems.Statements.LeukemiaNicheExclusion

/- PMC11055880 · Eqs. 2–5, η₀ before Eq. 2 and equilibria following Eq. 5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11055880/ -/
noncomputable def gate (u : ℝ) := 1/(1+u)
theorem nonvacuous : gate 1=1/2 := by norm_num [gate]

end BioProblems.Statements.LeukemiaNicheExclusion
