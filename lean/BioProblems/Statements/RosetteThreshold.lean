import Mathlib

namespace BioProblems.Statements.RosetteThreshold

/- 2211.05591 · Fig 1 and Supplement Mean-field model, model_junction2–5, lpunto1 and l1eQf · https://arxiv.org/src/2211.05591 -/
noncomputable def eqLength (L k g b : ℝ) := L*(2*k-b)/(2*k+g-b)
theorem nonvacuous : eqLength 1 1 1 1=1/2 := by norm_num [eqLength]

end BioProblems.Statements.RosetteThreshold
