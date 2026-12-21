import Mathlib

namespace BioProblems.Statements.PeriodicSlab

/- 1.13aa–1.155, thm:1.1a, thm:1.1, thm:1.2 and 1.17
   https://arxiv.org/src/2508.19954 -/

noncomputable def multiplier (m T avg b : ℝ) := Real.exp (m*T*(avg-b))
noncomputable def averagedDrop (p : ℝ → ℝ) :=
  ∀ x y : ℝ, 0 < x → x < y → p y / y < p x / x

theorem nonvacuous : multiplier 1 2 3 3 = 1 := by norm_num [multiplier]

end BioProblems.Statements.PeriodicSlab
