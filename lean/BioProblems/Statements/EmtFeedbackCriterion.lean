import Mathlib

namespace BioProblems.Statements.EmtFeedbackCriterion

/- arXiv:1307.4732 · Model and Methods, nine ODEs, Figs. 3–7 · https://arxiv.org/abs/1307.4732 -/
noncomputable def gap (a b c d : ℝ) := (1-a)*(1-d)-b*c
theorem nonvacuous : 0 < gap (1/2) (1/4) (1/4) (1/2) ∧
    gap (1/2) (1/2) (1/2) (1/2) = 0 ∧ gap (3/4) (3/4) (3/4) (3/4) < 0 := by
  norm_num [gap]

end BioProblems.Statements.EmtFeedbackCriterion
