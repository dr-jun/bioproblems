import Mathlib

namespace BioProblems.Statements.TumorResponseCalibration

/- PMC9469692, Results Modeling the intrinsic tumor growth, displayed TGR equation, Figs 1 and 3 · https://doi.org/10.1002/psp4.12836 -/
noncomputable def response (r z : ℝ) : ℝ := r+(1-r)/(1+z)

theorem nonvacuous : response (-1/2) 0 = 1 ∧ response (-1/2) 2 = 0 := by
  norm_num [response]

end BioProblems.Statements.TumorResponseCalibration
