import Mathlib

/- TrackBNine · General formulation, BasicEquation, costFunction, Optimality and OptimalClosedForm
   https://arxiv.org/src/2502.12079 -/
namespace BioProblems.Statements.SynergyBox
noncomputable section

def action (u v : ℝ) := (u+v)/4 + u*v/2
def ham (u v : ℝ) := (u^2+v^2)/2 - action u v
def mixingGap (u v : ℝ) := (u^2+v^2)/2 - u - v + 2*u*v + 1/2

theorem nonvacuous : action (1/2) (1/2) = 3/8 ∧
    mixingGap 0 1 = 0 ∧ mixingGap 1 0 = 0 := by norm_num [action,mixingGap]

end
end BioProblems.Statements.SynergyBox
