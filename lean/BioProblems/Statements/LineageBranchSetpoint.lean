import Mathlib

namespace BioProblems.Statements.LineageBranchSetpoint

/- PMC4378012 · Eqs. 1–4, Figs. 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4378012/ -/
noncomputable def traceAt (v d x dp : ℝ) := 2*v*x*dp-d
theorem nonvacuous : traceAt 1 1 1 (-1) = -3 := by norm_num [traceAt]

end BioProblems.Statements.LineageBranchSetpoint
