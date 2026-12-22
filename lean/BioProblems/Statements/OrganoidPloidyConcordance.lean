import Mathlib

namespace BioProblems.Statements.OrganoidPloidyConcordance

/- PMC6328084 · Copy number variation, Ranking concordance or discordance between models and chromosome-specific concordance · https://pmc.ncbi.nlm.nih.gov/articles/PMC6328084/ -/
noncomputable def agrees (x y p q : ℝ) : Prop := |x/p-y/q| ≤ 1/4
noncomputable def score (i t x c : ℝ) := i/(t+x-c)

theorem nonvacuous : agrees 2 4 2 4 ∧ ¬agrees 2 4 1 1 := by norm_num [agrees]

end BioProblems.Statements.OrganoidPloidyConcordance
