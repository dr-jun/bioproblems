import Mathlib

namespace BioProblems.Statements.TouchDomeLibraryRank

/- PMC10798558 · Fig. 1D, Bayesian negative binomial regression in single-cell analysis, lineage tracing · https://pmc.ncbi.nlm.nih.gov/articles/PMC10798558/ -/
def mu (s x c : ℝ) := s*x+c

theorem nonvacuous : ∃ s c x y : ℝ, 0 < x ∧ x < y ∧ mu s x c = 3 ∧ mu s y c = 4 := by
  exact ⟨1,2,1,2, by norm_num [mu]⟩

end BioProblems.Statements.TouchDomeLibraryRank
