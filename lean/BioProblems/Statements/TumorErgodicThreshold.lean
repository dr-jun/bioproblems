import Mathlib

namespace BioProblems.Statements.TumorErgodicThreshold

/- nonmodel, Smodel, stationary, extinction and bistability remark
   https://arxiv.org/src/2509.11048 -/

noncomputable def ratioBase : ℝ := 4/((7/2)^2*(3/2))
noncomputable def linearCoeff : ℝ := 1+ratioBase*(4/7+2/3)
noncomputable def driftBound (y : ℝ) := (-y^2+linearCoeff*y)/100

theorem nonvacuous : 0 < ratioBase ∧ 0 < linearCoeff ∧ (0:ℝ) < 1/100 := by
  norm_num [ratioBase,linearCoeff]

end BioProblems.Statements.TumorErgodicThreshold
