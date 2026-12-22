import Mathlib

namespace BioProblems.Statements.CypReciprocalResponse

/- PMC3942699 · Results, A mathematical model for miRNA function, displayed formula m1, Fig. 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3942699/ -/
noncomputable def eff (a b x : ℝ) := 1/(a+b*x)
theorem nonvacuous : eff 1 1 0=1 ∧ eff 1 1 1=1/2 := by norm_num [eff]

end BioProblems.Statements.CypReciprocalResponse
