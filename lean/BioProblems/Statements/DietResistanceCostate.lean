import Mathlib

/- Model3, ocp, thm6, thm7 (adjoint1–2, optimalitycond), Simulation results
   https://arxiv.org/src/2301.10553 -/
namespace BioProblems.Statements.DietResistanceCostate
noncomputable section

def transferTerm (m k R d p : ℝ) := p*(m*k*R-d)
def printedTerm (m k R d p : ℝ) := p*(m*k*R+d)

theorem nonvacuous :
    (0:ℝ) < 99/100 ∧ (99:ℝ)/100 < 1 ∧
    (0:ℝ) < 1/2 ∧ transferTerm 1 1 0 (1/2) 1 = -(1/2) ∧
    printedTerm 1 1 0 (1/2) 1 = 1/2 := by
  norm_num [transferTerm, printedTerm]

end
end BioProblems.Statements.DietResistanceCostate
