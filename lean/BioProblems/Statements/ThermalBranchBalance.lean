import Mathlib

namespace BioProblems.Statements.ThermalBranchBalance

/- PMC5771102 · Fig. 1a, Eqs. (1)–(6), bifurcation geometry and phase change · https://pmc.ncbi.nlm.nih.gov/articles/PMC5771102/ -/
noncomputable def cap (q d f u x : ℝ) := q/d+f+(u-f)*x/d
noncomputable def enthalpy (q d f u x : ℝ) :=
  q*x/d + f*x + (u-f)*x^2/(2*d)
noncomputable def spatialHeat (v t₁ t₂ : ℝ) := v*(t₁-t₂)
theorem nonvacuous : enthalpy 250 7 1.8 3.6 7 = 268.9 := by norm_num [enthalpy]

end BioProblems.Statements.ThermalBranchBalance
