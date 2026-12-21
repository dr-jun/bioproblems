import Mathlib

namespace BioProblems.Statements.MutationSplitDispersion

/- PMC13058938 · SPG process, Eqs. 3–8 and derivation after Eq. 11 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13058938/ -/
def moments (m v a t : ℝ) : Prop := a*t=m ∧ a*t^2=v
theorem nonvacuous : moments 2 8 (1/2) 4 := by norm_num [moments]

end BioProblems.Statements.MutationSplitDispersion
