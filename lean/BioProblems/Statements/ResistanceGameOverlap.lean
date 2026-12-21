import Mathlib

namespace BioProblems.Statements.ResistanceGameOverlap

/- PMC12338505, Eq. 1, Fig. 1b, Agent-based model and data acquisition · https://doi.org/10.1101/2025.07.09.664005 -/
def advantage (A B C D x : ℝ) := x*A+(1-x)*B-x*C-(1-x)*D
theorem nonvacuous : advantage (1/10) (1/10) (1/20) (1/20) (1/2) > 0 := by
  norm_num [advantage]

end BioProblems.Statements.ResistanceGameOverlap
