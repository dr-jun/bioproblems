import Mathlib

namespace BioProblems.Statements.MembraneForceRecovery

/- PMC9320649 · Eqs. (1)–(5), §§2.1–2.2, Table 1 and Appendix A · https://pmc.ncbi.nlm.nih.gov/articles/PMC9320649/ -/
noncomputable def pot (x : ℝ) := x^3-x
noncomputable def force (e t d v w x z : ℝ) := e*t*v-d*e*w+d/e*pot x-z
theorem nonvacuous : force 1 1 1 0 0 1 0=0 := by norm_num [force,pot]

end BioProblems.Statements.MembraneForceRecovery
