import Mathlib

/- system0, Jcost, OC_problem, assumptions A1–A9 and thm:optimal_control
   https://arxiv.org/src/2503.09208 -/
namespace BioProblems.Statements.NonlocalDoseInfimum
noncomputable section

def gate (I : ℝ) := if I>0 then (1:ℝ) else 0
theorem nonvacuous : gate 0=0 ∧ gate (1/2)=1 := by norm_num [gate]

end
end BioProblems.Statements.NonlocalDoseInfimum
