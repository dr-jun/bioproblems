import Mathlib

/- p1–ini, cost:i, Uad:i, P1/P2, F1, U1/U2, C1–C3, longtime, thm:minimizer, difft, necess1.
   https://arxiv.org/src/1901.07500 -/
namespace BioProblems.Statements.TreatmentTime
noncomputable section

def kink (t : ℝ) := max 0 (t-1)
theorem nonvacuous : kink 1 = 0 ∧ kink 2 = 1 := by norm_num [kink]

end
end BioProblems.Statements.TreatmentTime
