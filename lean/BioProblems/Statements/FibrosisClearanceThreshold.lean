import Mathlib

namespace BioProblems.Statements.FibrosisClearanceThreshold

/- PMC11543426 · Eqs. (1)–(14), especially (7)–(9), (13)–(14) · https://pmc.ncbi.nlm.nih.gov/articles/PMC11543426/ -/
noncomputable def coll (p e m a x : ℝ) := p-e*m-a*x
noncomputable def repair (p e m a x : ℝ) := p-min p (e*m)-a*x

theorem nonvacuous : coll 1 1 2 1 0 = -1 := by norm_num [coll]

end BioProblems.Statements.FibrosisClearanceThreshold
