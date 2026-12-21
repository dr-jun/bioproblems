import Mathlib

namespace BioProblems.Statements.EpithelialWaveObstruction

/- PMC4403800, Eqs. 18–28, Steady States & Traveling Fronts, Fig. 7 · https://doi.org/10.1016/j.jtbi.2010.05.029 -/
noncomputable def source (a c x : ℝ) := c * Real.exp (-a*x^2)
noncomputable def hill (u k : ℝ) (n : ℕ) := u^n/(k^n+u^n)

theorem nonvacuous : source 1 1 0 = 1 := by norm_num [source]

end BioProblems.Statements.EpithelialWaveObstruction
