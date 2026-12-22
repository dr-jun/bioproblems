import Mathlib

namespace BioProblems.Statements.RvxEnergySelectivity

/- PMC5562737 · Table 2, Energy origin of selective mechanism, Eqs. (1)–(5) · https://pmc.ncbi.nlm.nih.gov/articles/PMC5562737/ -/
def free (e v p n entropy : ℝ) := (e+v)+(p+n)+entropy

theorem nonvacuous : free (-6.27) (-8.63) 8.95 (-1.23) 2.17 = -5.01 := by norm_num [free]

end BioProblems.Statements.RvxEnergySelectivity
