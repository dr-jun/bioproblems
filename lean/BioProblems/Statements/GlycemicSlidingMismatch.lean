import Mathlib

namespace BioProblems.Statements.GlycemicSlidingMismatch

/- PMC11602081 · Eqs. (1)–(12), (16)–(39), Table 2 and Section 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11602081/ -/
noncomputable def surfaceRate (d z : ℝ) :=
  ((88/10000)*d-(52/10000)*(712/100)*z)/12

theorem nonvacuous : surfaceRate 4 0 = 11/3750 := by norm_num [surfaceRate]

end BioProblems.Statements.GlycemicSlidingMismatch
