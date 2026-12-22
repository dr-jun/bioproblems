import Mathlib

namespace BioProblems.Statements.HypoxicRobinOrientation

/- PMC3510407 · Eqs. (1a)–(1c), (2) and vessel exchange conditions · https://pmc.ncbi.nlm.nih.gov/articles/PMC3510407/ -/
noncomputable def fieldO (l j v w x : ℝ) := v+(w-v)/(l+2*j)*(j+x)
theorem nonvacuous : fieldO 1 1 1 3 0 = 5/3 := by norm_num [fieldO]

end BioProblems.Statements.HypoxicRobinOrientation
