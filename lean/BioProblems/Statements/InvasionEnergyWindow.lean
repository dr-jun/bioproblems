import Mathlib

/- model, ini, thm1–thm3, P_h-matrix, ec_differentiate and group1r
   https://arxiv.org/src/2302.04765 -/
namespace BioProblems.Statements.InvasionEnergyWindow
noncomputable section

def det4 (u b h e a d : ℝ) :=
  4*u*b*e-u*(b*h-e)^2-a^2*e+a*d*(b*h-e)-b*d^2
theorem nonvacuous : 0 < det4 1 1 1 1 1 1 := by norm_num [det4]

end
end BioProblems.Statements.InvasionEnergyWindow
