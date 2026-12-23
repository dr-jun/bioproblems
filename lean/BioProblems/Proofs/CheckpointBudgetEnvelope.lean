import BioProblems.Statements.CheckpointBudgetEnvelope
open BioProblems.Statements.CheckpointBudgetEnvelope

namespace BioProblems.Proofs.CheckpointBudgetEnvelope

/- PMC9076131 · Model outcomes, Tables 2–3, Fig. 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9076131/ -/
theorem solution_all (w : ℝ) :
    score w 1.1798 179917.3 < max (score w 0.9499 82258.38) (score w 1.4244 193773.7) ∧
    score w 1.8428 218835.8 < max (score w 0.8948 85295.8) (score w 2.4669 290933.7) := by
  unfold score
  constructor
  · rcases le_total w 235000 with h|h
    · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
    · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  · rcases le_total w 131000 with h|h
    · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
    · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)

theorem solution_switch (w : ℝ) :
    score w 1.4244 193773.7 - score w 0.9499 82258.38 = w*0.4745-111515.32 ∧
    score w 2.4669 290933.7 - score w 0.8948 85295.8 = w*1.5721-205637.9 := by
  unfold score
  constructor <;> ring

theorem solution_individual_comparisons :
    score 200000 1.1798 179917.3 < score 200000 1.4244 193773.7 ∧
    score 200000 1.4244 193773.7 < score 200000 0.9499 82258.38 ∧
    score 200000 0.8948 85295.8 < score 200000 1.8428 218835.8 ∧
    score 200000 1.8428 218835.8 < score 200000 2.4669 290933.7 := by norm_num [score]

theorem solution_deltas :
    (1.4244 : ℝ)-0.9499 = 0.4745 ∧ (1.4244 : ℝ)-0.9499 ≠ 0.4746 ∧
    (1.8428 : ℝ)-0.8948 = 0.948 ∧ (1.8428 : ℝ)-0.8948 ≠ 0.9479 := by norm_num

end BioProblems.Proofs.CheckpointBudgetEnvelope
