import Mathlib

namespace BioProblems.Statements.InductionTransfer

/- PMC7669719, Methods Eqs 1–14 and authors' Dynamic_resistancelib · https://doi.org/10.1158/0008-5472.CAN-19-3883 -/
def transfer (A B k R P : ℝ) := (A*R+k*P,(B-k)*P)
theorem nonvacuous : transfer 2 1 1 0 1 = (1,0) := by norm_num [transfer]

end BioProblems.Statements.InductionTransfer
