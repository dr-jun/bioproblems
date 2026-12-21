import Mathlib

namespace BioProblems.Statements.PorousFrontDistance

/- main, main2, 1.1, L.5.3, T.main_weaker_assumption, C.6.2_weaker_assumption, T.main, 6.112
   https://arxiv.org/src/2403.05804 -/

noncomputable def nearby (x t y s r : ℝ) : Prop := |x-y|+|t-s| ≤ r
noncomputable def correctPower (z : ℝ) (n : ℕ) := z^(2*n-1)

theorem nonvacuous : nearby 2 1 2 (3/4) (1/4) := by norm_num [nearby]

end BioProblems.Statements.PorousFrontDistance
