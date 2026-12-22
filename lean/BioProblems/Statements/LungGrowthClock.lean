import Mathlib

namespace BioProblems.Statements.LungGrowthClock

/- PMC9808481 · Methods (TGR, TG, inclusive CT dates), Tables 1–2, Figs. 1–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9808481/ -/
noncomputable def growth (r t : ℝ) := 100*(Real.exp (3*Real.log r/t)-1)

theorem nonvacuous : growth 1 1=0 := by simp [growth]

end BioProblems.Statements.LungGrowthClock
