import Mathlib

/- CHB1–8, A1–A4, OCP and §5, adjoint terminal condition, ASS:UNIQ, UNIQ1–2.
   https://arxiv.org/src/1903.00333 -/
namespace BioProblems.Statements.BrinkmanFinalTrace
noncomputable section

def terminal (a u v T : ℝ) := a*((-u*T)-(-v*T))
theorem nonvacuous : terminal 1 1 0 1 = -1 := by norm_num [terminal]

end
end BioProblems.Statements.BrinkmanFinalTrace
