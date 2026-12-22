import Mathlib

namespace BioProblems.Statements.BreastSplineAmbiguity

/- PMC10025957 · Fig. 5, nonlinear model, lrm formula and validation cohort · https://pmc.ncbi.nlm.nih.gov/articles/PMC10025957/ -/
noncomputable def curve (x : ℝ) := (max 0 x)^3-2*(max 0 (x-1/4))^3+(max 0 (x-1/2))^3
theorem nonvacuous : curve 0 = 0 ∧ curve 1 = 9/32 := by norm_num [curve]

end BioProblems.Statements.BreastSplineAmbiguity
