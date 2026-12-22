import Mathlib

namespace BioProblems.Statements.ReprogrammingTemporalCouplings

/- PMC6402800, STAR Methods, Estimating growth and death rates and computing transport maps, Figs. 1–2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6402800/ -/
noncomputable def cellMean (n b d t : ℝ) := n*Real.exp ((b-d)*t)
theorem nonvacuous : cellMean 1 1 1 1=1 := by norm_num [cellMean]

end BioProblems.Statements.ReprogrammingTemporalCouplings
