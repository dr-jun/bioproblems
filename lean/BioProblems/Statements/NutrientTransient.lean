import Mathlib

/- phi–initial, ass 1, weak form phi1–initial1, e10b, main/e49, w–z, e40.
   https://arxiv.org/src/2010.11108 -/
namespace BioProblems.Statements.NutrientTransient
noncomputable section

def reaction (w u : ℝ) := 1-2*w-3*(1-u)
def supply (s : ℝ) := 8-8*s
def mode (t x : ℝ) := Real.exp (-t)*Real.sin x
def nutrient (t x : ℝ) := 1+Real.exp (-t)*(4*t-(1-Real.exp (-4*t))*Real.cos (2*x))
theorem nonvacuous : mode 0 0 = 0 ∧ nutrient 0 0 = 1 ∧ supply 1 = 0 := by
  norm_num [mode,nutrient,supply]

end
end BioProblems.Statements.NutrientTransient
