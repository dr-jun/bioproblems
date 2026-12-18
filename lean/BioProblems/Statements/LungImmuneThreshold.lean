import Mathlib

/- 10.1038/s41598-024-66593-x · Eqs. (1)–(2), sensitivity analysis, Theorems 1 and 3–5.
   Machine-checked component of TrackBEight §8. Scope and analytic arguments there. -/
namespace BioProblems.Statements.LungImmuneThreshold
noncomputable section

def rzero (mu rho k l w : ℝ) := mu*rho/(k*(l+w))
def tumor (a b g f t c : ℝ) := a*t*(1-b*t)-g*t-f*c*t
theorem nonvacuous : rzero 1 1 1 1 1 = 1/2 ∧ tumor 2 1 1 1 (1/4) 0 > 0 := by
  norm_num [rzero,tumor]

end
end BioProblems.Statements.LungImmuneThreshold
