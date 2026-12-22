import Mathlib

namespace BioProblems.Statements.OcularAdvectionScale

/- PMC8790337 · Discussion, poroelastic relaxation time and Darcy speed · https://pmc.ncbi.nlm.nih.gov/articles/PMC8790337/ -/
noncomputable def delay (r a f b : ℝ) := f*(r-a)^3/(a*b)
noncomputable def lengthScale (r a f b : ℝ) := delay r a f b*(b/r)

theorem nonvacuous : lengthScale 2 1 1 1 = 1/2 := by norm_num [lengthScale, delay]

end BioProblems.Statements.OcularAdvectionScale
