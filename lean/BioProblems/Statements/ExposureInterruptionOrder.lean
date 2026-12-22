import Mathlib

namespace BioProblems.Statements.ExposureInterruptionOrder

/- PMC8450605 · Eqs. (1)–(2), Table 1, Figs. 1–4 and Methods on resumption · https://pmc.ncbi.nlm.nih.gov/articles/PMC8450605/ -/
noncomputable def onStep (a u x : ℝ) := a+(x-a)*u
noncomputable def offStep (v x : ℝ) := x*v
theorem nonvacuous : onStep 1 (1/2) 0 = 1/2 ∧ offStep (1/2) 1 = 1/2 := by
  norm_num [onStep,offStep]

end BioProblems.Statements.ExposureInterruptionOrder
