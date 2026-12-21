import Mathlib

namespace BioProblems.Statements.NutrientEntropyWindow

/- Flog, hp:h, hp:alpha, hp:b, CH1w–brinkw, teo:main and teo:main2 · https://arxiv.org/abs/2411.12505 -/
noncomputable def exponent (p : ℝ) := 6*p/(12-5*p)
theorem nonvacuous : exponent 2=6 := by norm_num [exponent]

end BioProblems.Statements.NutrientEntropyWindow
