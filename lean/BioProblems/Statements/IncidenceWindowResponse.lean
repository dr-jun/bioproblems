import Mathlib

namespace BioProblems.Statements.IncidenceWindowResponse

/- Eqs. (1)–(9), prop:q-only-corrected, prop:c-only-corrected and thm:cvq-dominate-corrected
   https://arxiv.org/src/2511.19964 -/

noncomputable def exactResponse (early late : ℝ) := Real.exp (late+early)
noncomputable def printedResponse (early before : ℝ) := Real.exp (early+before)
noncomputable def firstRate (a b m x y : ℝ) := a*(2*x-1)-b+m*(y-1)
theorem nonvacuous : firstRate 3 1 1 1 1 > 0 ∧ firstRate 3 4 1 1 1 < 0 := by
  norm_num [firstRate]

end BioProblems.Statements.IncidenceWindowResponse
