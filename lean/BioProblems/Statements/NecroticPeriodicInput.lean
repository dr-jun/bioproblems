import Mathlib

/- Eqs. (1.1)–(1.5), (1.7), A1–A3, thm-1.1
   https://arxiv.org/src/2110.04688 -/
namespace BioProblems.Statements.NecroticPeriodicInput
noncomputable section

def rate (s b d n : ℝ) := if d < s then b else -n
def fluxMass (b R G : ℝ) := R*G/b

theorem nonvacuous : rate 1 0 1 2 = -2 ∧ rate 2 3 1 2 = 3 := by norm_num [rate]

end
end BioProblems.Statements.NecroticPeriodicInput
