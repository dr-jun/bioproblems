import Mathlib

namespace BioProblems.Statements.ImmunoglobulinEnvelope

/- PMC8478771, equations (1)–(5), Figs. 5, 7 and 8 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8478771/ -/
noncomputable def g (b m q : ℝ) := b*(1-m+m*q)
theorem nonvacuous : g 6 (2/3) (1/4) = 3 ∧ g 6 (2/3) (1/8) < 3 := by norm_num [g]

end BioProblems.Statements.ImmunoglobulinEnvelope
