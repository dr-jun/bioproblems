import Mathlib

/- ODE Tumor Growth Models, Eqs. (1)–(5), model comparison and power-law discussion.
   https://arxiv.org/src/1312.4857 -/
namespace BioProblems.Statements.GrowthLawIdentity
noncomputable section

def odds (p : ℝ) := p/(88/7-p)
def powerSample (t : ℝ) := (1+t)^2
theorem nonvacuous : odds (powerSample 0) = 7/81 ∧ odds (powerSample 1) = 7/15 := by
  norm_num [odds,powerSample]

end
end BioProblems.Statements.GrowthLawIdentity
