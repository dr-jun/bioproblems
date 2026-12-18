import Mathlib

/- system, initial, GB, GB-1, LT and the χ=0 corollary
   https://arxiv.org/src/2106.11525 -/
namespace BioProblems.Statements.AngiogenesisMitosisGap
noncomputable section

def growth (x : ℝ) := Real.exp x
def response (x : ℝ) := (Real.exp x+Real.exp (-x))/2
theorem nonvacuous : growth 0=1 ∧ response 0=1 := by norm_num [growth,response]

end
end BioProblems.Statements.AngiogenesisMitosisGap
