import Mathlib

namespace BioProblems.Statements.RadiationRepairMemory

/- PMC5465389, Eqs 1a–9b and experimental protracted fractions · https://doi.org/10.1093/jrr/rrw110 -/
noncomputable def stepX (x q k b : ℝ) := k*x*q/(k+2*b*x*(1-q))
theorem nonvacuous : stepX 1 (1/2) 1 1 = 1/4 := by norm_num [stepX]

end BioProblems.Statements.RadiationRepairMemory
