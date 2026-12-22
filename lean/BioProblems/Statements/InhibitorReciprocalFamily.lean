import Mathlib

namespace BioProblems.Statements.InhibitorReciprocalFamily

/- PMC10288352 · Eqs. (1)–(3), Fig. 2a–b and inhibition analysis · https://pmc.ncbi.nlm.nih.gov/articles/PMC10288352/ -/
noncomputable def line (m v k h i x : ℝ) := (m*x*(1+i/k)+1+i/h)/v

theorem nonvacuous : line 1 1 1 2 1 (-1/2) = 1/2 := by norm_num [line]

end BioProblems.Statements.InhibitorReciprocalFamily
