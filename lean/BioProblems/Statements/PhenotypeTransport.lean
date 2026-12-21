import Mathlib

namespace BioProblems.Statements.PhenotypeTransport

/- advection-selection-mutation, eq f_S, advection-selection-mutation_re and entropy-dependent equation · https://arxiv.org/abs/2309.09569 -/
def push (J u : ℝ) := J*u
theorem nonvacuous : push 6 2 = 12 := by norm_num [push]

end BioProblems.Statements.PhenotypeTransport
