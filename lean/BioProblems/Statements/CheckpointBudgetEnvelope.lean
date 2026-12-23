import Mathlib

namespace BioProblems.Statements.CheckpointBudgetEnvelope

/- PMC9076131 · Model outcomes, Tables 2–3, Fig. 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9076131/ -/
def score (w q c : ℝ) := w*q-c

theorem nonvacuous : score 200000 1.4244 193773.7 < score 200000 0.9499 82258.38 := by
  norm_num [score]

end BioProblems.Statements.CheckpointBudgetEnvelope
