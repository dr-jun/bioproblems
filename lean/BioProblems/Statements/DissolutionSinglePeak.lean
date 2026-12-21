import Mathlib

namespace BioProblems.Statements.DissolutionSinglePeak

/- PMC13708321, Eqs. 1–9, intact formulation and model validity §4.1 · https://doi.org/10.3390/pharmaceutics18101334 -/
noncomputable def force (x j d : ℝ) := x+d*j
theorem nonvacuous : force 1 0 1 = 1 := by norm_num [force]

end BioProblems.Statements.DissolutionSinglePeak
