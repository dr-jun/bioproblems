import Mathlib

namespace BioProblems.Statements.TumorAdhesionCusp

/- eqs pone, poneA and ptheory, Appendix interaction forces, Fig. nvst · https://arxiv.org/abs/1906.11292 -/
noncomputable def pressure (G E r s x : ℝ) := (G+r*x)*(E+s*x)/x
theorem nonvacuous : pressure 1 1 1 1 1 = 4 := by norm_num [pressure]

end BioProblems.Statements.TumorAdhesionCusp
