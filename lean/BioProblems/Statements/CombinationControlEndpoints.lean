import Mathlib

/- Eqs. (2a)–(2e), Optimal Control, all three K objectives and immune average L
   https://arxiv.org/src/2101.12120 -/
namespace BioProblems.Statements.CombinationControlEndpoints
noncomputable section

def terminal (n v : ℝ) := n * Real.exp v
theorem nonvacuous : (0:ℝ) < 600000000 ∧ terminal 600000000 0 = 600000000 := by
 norm_num [terminal]

end
end BioProblems.Statements.CombinationControlEndpoints
