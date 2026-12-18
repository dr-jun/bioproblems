import Mathlib

/- 10.1038/s41598-025-23149-x · Eq. (1), matrix form (3), Theorems 4.3 and 5.4.
   Machine-checked component of TrackBEight §7. Scope and analytic arguments there. -/
namespace BioProblems.Statements.EndometrialStability
noncomputable section

-- Eq. (1), effective coefficients at zero input, θ=1 in the classical case.
def core (t a c : ℝ) : ℝ × ℝ × ℝ :=
  (2*t*(1-t/2)-t*a-t+a, c/10+19*t*a/10-a*c-a, c*(1-c/4)-3*a*c/(2*(1+c)))
def block (x : ℝ) := (x+1/10)*(x-1/8)-27/40
theorem nonvacuous : core 1 1 1 = (0,0,0) := by norm_num [core]

end
end BioProblems.Statements.EndometrialStability
