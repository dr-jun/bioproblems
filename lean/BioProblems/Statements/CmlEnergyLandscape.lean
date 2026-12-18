import Mathlib

/- eq:model_1, thm2.a, thm2.b, thm2.2_p, thm2.2, thm2.aaa
   https://arxiv.org/src/2503.13516 -/
namespace BioProblems.Statements.CmlEnergyLandscape
noncomputable section

def force (d e s h k n l : ℝ) := s + k*n*h - (d+e)*l
def diss (a v w z n r : ℝ) := -a*v^2 + (w-z)*(r-n)
def cubic (a b c d e g k m s u v x : ℝ) :=
  c*(s*(m*g+(m+k)*x)+u*k*v*x) - a*(1-b*x)*(d+e*x)*(m*g+(m+k)*x)

theorem nonvacuous : cubic 2 1 1 1 1 1 1 1 1 1 1 0 < 0 ∧
    0 < cubic 2 1 1 1 1 1 1 1 1 1 1 1 := by norm_num [cubic]

end
end BioProblems.Statements.CmlEnergyLandscape
