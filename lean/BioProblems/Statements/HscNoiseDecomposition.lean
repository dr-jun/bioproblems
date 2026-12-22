import Mathlib

namespace BioProblems.Statements.HscNoiseDecomposition

/- PMC3120839 · Eqs. (1)–(2), Fig. 1D, Fig. 2 and cluster stability supplement · https://pmc.ncbi.nlm.nih.gov/articles/PMC3120839/ -/
noncomputable def cov2 (u v x y : ℝ) := (u^2+v^2)/(x^2+y^2)
theorem nonvacuous : cov2 1 1 1 1=1 := by norm_num [cov2]

end BioProblems.Statements.HscNoiseDecomposition
