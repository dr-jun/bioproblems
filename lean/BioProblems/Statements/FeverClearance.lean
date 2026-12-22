import Mathlib

namespace BioProblems.Statements.FeverClearance

/- PMC13593700 · Final CL equation, Tables I–IV, covariate selection and verification -/
noncomputable def feverCL (c t : ℝ) := if t < 38 then c else 1.27*c
theorem nonvacuous : feverCL 1 (37.99)=1 ∧ feverCL 1 38=1.27 := by norm_num [feverCL]

end BioProblems.Statements.FeverClearance
