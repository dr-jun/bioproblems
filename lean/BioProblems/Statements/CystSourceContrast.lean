import Mathlib

namespace BioProblems.Statements.CystSourceContrast

/- PMC9789147 · Figs. 1–3, Hydrostatic pressure calculation, source data sheets Figure 6g glucose and Figure 6g PBS -/
noncomputable def headPressure (h : ℝ) : ℝ := 997*9.81*h
theorem nonvacuous : headPressure 0.2-headPressure 0.12=782.4456 := by norm_num [headPressure]

end BioProblems.Statements.CystSourceContrast
