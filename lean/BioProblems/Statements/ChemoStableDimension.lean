import Mathlib

/- Eqs. (1.3), (1.8)–(1.11), Remark 3.1, Theorems 4.1–4.2
   https://arxiv.org/src/1803.05330 -/
namespace BioProblems.Statements.ChemoStableDimension
noncomputable section

def kill (u : ℝ) := 2*(1-Real.exp (-u))
theorem nonvacuous : kill (Real.log 4) = 3/2 := by
  unfold kill
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 4)]
  norm_num

end
end BioProblems.Statements.ChemoStableDimension
