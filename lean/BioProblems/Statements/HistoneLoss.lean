import Mathlib

namespace BioProblems.Statements.HistoneLoss

/- Model Dynamics, Figures 4–6, Results 4.1–4.4 and Discussion · https://arxiv.org/abs/1306.2353 -/
def safeWindow (i l N : ℤ) := 1 ≤ i - l ∧ i + l ≤ N
theorem nonvacuous : safeWindow 3 2 80 := by unfold safeWindow; omega

end BioProblems.Statements.HistoneLoss
