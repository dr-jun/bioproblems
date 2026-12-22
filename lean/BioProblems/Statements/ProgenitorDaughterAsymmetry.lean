import Mathlib

namespace BioProblems.Statements.ProgenitorDaughterAsymmetry

/- PMC6146018 · Results, imaging analysis and asymmetry cutoff · https://pmc.ncbi.nlm.nih.gov/articles/PMC6146018/ -/
noncomputable def imbalance (a b : ℝ) := (a-b)/(a+b)
theorem nonvacuous : ∃ a b : ℝ, 0 < b ∧ b < a ∧ imbalance a b = 1/5 := ⟨3,2,by norm_num [imbalance]⟩

end BioProblems.Statements.ProgenitorDaughterAsymmetry
