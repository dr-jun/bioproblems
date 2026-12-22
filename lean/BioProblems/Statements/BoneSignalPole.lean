import Mathlib

namespace BioProblems.Statements.BoneSignalPole

/- PMC8730472 · Eqs. (1)–(20), Tables 1–2, Figs. 9–10 -/
noncomputable def tSource (d a h x : ℝ) := (d+x)*(a+x)/(h+d+x)
theorem nonvacuous : tSource 1 2 1 0=1 ∧ tSource 1 2 1 1=2 := by norm_num [tSource]

end BioProblems.Statements.BoneSignalPole
