import Mathlib

namespace BioProblems.Statements.AngiogenicOrbit

/- NC, bdry_nc, bdry_derivative_nc, thm_NC, NP, zeroth and thm_NP
   https://arxiv.org/src/1903.04372 -/

noncomputable def gap (s e n q : ℝ) := n-s*q-e*q^2
noncomputable def gapRate (s e n q : ℝ) := n*(q-s)-(s+2*e*q)*(gap s e n q/e)
theorem nonvacuous : gap 1 1 (1/2) (1/2) < 0 := by norm_num [gap]

end BioProblems.Statements.AngiogenicOrbit
