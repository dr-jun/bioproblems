import Mathlib

namespace BioProblems.Statements.HepaticExposureCrossover

/- PMC6182466 · Mechanistic Information (1)–(6), (9), Table 3, Fig. 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6182466/ -/
noncomputable def auc (D Q K f : ℝ) := D/(Q*(K*f/(Q+K*f)))
noncomputable def plasma (g : ℝ) := 1-(39.1-0.0544*g-0.0021*g^2)/100
noncomputable def protein (g : ℝ) := (45.8-0.1775*g-0.0033*g^2)*100/7

theorem nonvacuous : ∃ D Q K f : ℝ, 0 < D ∧ 0 < Q ∧ 0 < K ∧ 0 < f ∧ f < 1 ∧
    auc D Q K f = 2 := by
  exact ⟨1,1,2,1/2, by norm_num [auc]⟩

end BioProblems.Statements.HepaticExposureCrossover
