import Mathlib

namespace BioProblems.Statements.PressureRecruitment

/- PMC11614875, multiscale model, pressure-dependent S transition, velocity and recruitment equations · https://doi.org/10.1038/s41540-024-00472-z -/
noncomputable def gate (p : ℝ) := min 1 (max 0 p)
theorem nonvacuous : gate (1/2)=1/2 := by norm_num [gate]

end BioProblems.Statements.PressureRecruitment
