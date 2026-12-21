import Mathlib

namespace BioProblems.Statements.PlanarSpeedObstruction

/- Traveling-wave scenario, derivation_of_boundary, gamma_threshold_traveling, nonlinear_functional_map, thm:traveling_wave_bifurcation
   https://arxiv.org/src/2608.30796 -/

noncomputable def meanDefect (b R : ℝ) := b / (4*(1+b)) - 1/(4*R)
noncomputable def frontSpeed (b : ℝ) := 1/(2*(1+b))
noncomputable def graphSpeed (slope flux : ℝ) := (1+slope^2)*flux
noncomputable def neutralTest (b : ℝ) :=
  (1+b-Real.sqrt (1+b^2)) * Real.sqrt 2 *
    (Real.sqrt (1+b^2) + Real.sqrt 2) - (1+b)
theorem nonvacuous : 0 < frontSpeed (1/2) ∧ meanDefect (1/2) (3/2) < 0 := by
  norm_num [frontSpeed, meanDefect]

end BioProblems.Statements.PlanarSpeedObstruction
