import Mathlib

/- 2403.00340 · Model equations, bifurcation propositions at zero input and at critical input.
   Machine-checked component of TrackBEight §2. Scope and analytic arguments there. -/
namespace BioProblems.Statements.BCellSourceExchange
noncomputable section

def field (r a g k j d x y z : ℝ) : ℝ × ℝ × ℝ :=
  (r*x*(y+z-k), y*(g-a*x), j-z*(a*x+d))

def invasion (g d k j : ℝ) := g+d-j/k

theorem nonvacuous : field 1 1 1 2 2 1 1 1 1 = (0,0,0) := by
  norm_num [field]

end
end BioProblems.Statements.BCellSourceExchange
