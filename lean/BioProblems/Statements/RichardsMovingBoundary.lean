import Mathlib

/- 2506.05992 · Model 2, daily development function and supplement §1.3.
   Machine-checked component of TrackBEight §6. Scope and analytic arguments there. -/
namespace BioProblems.Statements.RichardsMovingBoundary
noncomputable section

def update (x g loss : ℝ) := max 0 (x+g-loss)
def G (x : ℝ) := x*(1-x)
theorem nonvacuous : G (1/4) = 3/16 ∧ G (3/4) = 3/16 := by norm_num [G]

end
end BioProblems.Statements.RichardsMovingBoundary
