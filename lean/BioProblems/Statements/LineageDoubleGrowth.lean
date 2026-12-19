import Mathlib

/- PA, c0ODE, ODEA, FX, slow proliferation preceding pstarnu and muless, J, detq, Y2, Ypm2 and detX.
   https://arxiv.org/src/2109.00123 -/
namespace BioProblems.Statements.LineageDoubleGrowth
noncomputable section

-- z = sqrt(X). F is 50000 times the equilibrium residual after clearing 1+z³.
def F (z : ℝ) := 45000*z^5 - 99000*z^3 + 54990*z^2 - 99
def frac (z : ℝ) := (998/1000-z^3)/(1+z^3)
def branchSlope (z : ℝ) := 225000*z^3-297000*z+109980
def stable (z : ℝ) := 0 < z ∧ 0 < frac z ∧ frac z < 1 ∧
  (1+frac z/10)*z^2 = 99/100*(1-frac z) ∧
  0 < 1+frac z/10 - (99/100+z^2/10)*(2997/1000*z)/(1+z^3)^2
theorem nonvacuous : F 0 < 0 ∧ F (1/20) > 0 ∧ F (9/10) < 0 ∧ F (99/100) > 0 := by
  norm_num [F]

end
end BioProblems.Statements.LineageDoubleGrowth
