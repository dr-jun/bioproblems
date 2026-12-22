import Mathlib

namespace BioProblems.Statements.BorrowingGridDecision

/- 2406.19346 · §§2–3, Selection criterion, Algorithm 1, Binomial appendix · https://arxiv.org/abs/2406.19346 -/
open Finset
noncomputable def score (s l : ℝ) (member : Bool) :=
  if 1/2 < s ∧ member=true then s*l else 0
theorem nonvacuous : score (3/4) 2 true=3/2 ∧ score (1/2) 4 true=0 := by
  norm_num [score]

end BioProblems.Statements.BorrowingGridDecision
