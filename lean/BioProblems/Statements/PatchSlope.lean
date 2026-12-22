import Mathlib

namespace BioProblems.Statements.PatchSlope

/- PMC7280149 · Eqs. (1)–(7), Tables 1, 3, 4, 8, 9, Figs. 3–5 -/
noncomputable def patchSecant (f : ℝ → ℝ) (x y : ℝ) := (f y-f x)/(y-x)
theorem nonvacuous : patchSecant (fun x => 70.485-5.006*x) 1 7 = -5.006 := by norm_num [patchSecant]

end BioProblems.Statements.PatchSlope
