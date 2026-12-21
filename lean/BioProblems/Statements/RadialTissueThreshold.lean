import Mathlib

namespace BioProblems.Statements.RadialTissueThreshold

/- eq:model, eq:regular-data, eq:remodeling-condition, thm:boundedness, thm:decay, thm:mass · https://arxiv.org/abs/2611.41518 -/
noncomputable def loadGap (m k : ℝ) := m*(m*k-8*Real.pi)
theorem nonvacuous : 0 < loadGap 1 (9*Real.pi) := by
  unfold loadGap
  linarith [Real.pi_pos]

end BioProblems.Statements.RadialTissueThreshold
