import Mathlib

namespace BioProblems.Statements.EquivalentFactorWindow

/- PMC12907708 · Statistical analysis (1)–(2), Figs. 3–7 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12907708/ -/
noncomputable def response (b t k x : ℝ) := b+x*(t-b)/(k+x)
noncomputable def inverseEq (b t k y : ℝ) := k*(y-b)/(t-y)
theorem nonvacuous : response 1 3 2 2=2 ∧ inverseEq 1 3 2 2=2 := by norm_num [response,inverseEq]

end BioProblems.Statements.EquivalentFactorWindow
