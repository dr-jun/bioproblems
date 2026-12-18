import Mathlib

/- LaTeX labels 1–5, J, Uad, Problem (P), 40–46
   https://arxiv.org/src/2007.05098 -/
namespace BioProblems.Statements.ProstateEffectBox
noncomputable section

def gap (k g x y : ℝ) := k*y^2/2-g*y-(k*x^2/2-g*x)
theorem nonvacuous : gap 0 1 2 1 = 1 ∧ gap 0 0 1 2 = 0 := by norm_num [gap]

end
end BioProblems.Statements.ProstateEffectBox
