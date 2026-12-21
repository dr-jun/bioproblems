import Mathlib

namespace BioProblems.Statements.LeukemiaSchedule

/- Hierarchical ODE, OTP, toxicity modeling, Appendix toxlin and odelin · https://arxiv.org/abs/1604.04913 -/
def anc (x b d cap : ℝ) (rest : Bool) := min (x + if rest then b else -d) cap

theorem nonvacuous : anc 1350 2000 350 3000 false = 1000 := by norm_num [anc]

end BioProblems.Statements.LeukemiaSchedule
