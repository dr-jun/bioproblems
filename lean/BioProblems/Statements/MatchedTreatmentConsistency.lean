import Mathlib

namespace BioProblems.Statements.MatchedTreatmentConsistency

/- PMC10946973 · §§2.1–2.3, multiple imputation, §4 Application and Figure 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10946973/ -/
noncomputable def target (h l : ℝ) : ℝ := l/(h+l)
noncomputable def paired (h c l d : ℝ) := target (min h c) (min l d)
noncomputable def score (t c : ℝ) := t / (t+c)

theorem nonvacuous : score 3 1 = 3/4 ∧ score 1 7 = 1/8 ∧
    0 < score 3 1 ∧ score 3 1 < 1 ∧ 0 < score 1 7 ∧ score 1 7 < 1 := by
  norm_num [score]

end BioProblems.Statements.MatchedTreatmentConsistency
