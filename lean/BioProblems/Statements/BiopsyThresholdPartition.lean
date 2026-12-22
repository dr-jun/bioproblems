import Mathlib

namespace BioProblems.Statements.BiopsyThresholdPartition

/- arXiv 2209.00105, Personalized Biopsy Schedules, Generation of Personalized Schedules, threshold objective and visit rule · https://arxiv.org/abs/2209.00105 -/
noncomputable def visit (risk : ℕ → ℕ → ℝ) (φ : ℝ) (i : ℕ) : List ℕ → List ℕ
  | [] => []
  | j :: rest => if φ ≤ risk i j then j :: visit risk φ j rest else visit risk φ i rest

noncomputable def loss (a b n d : ℝ) := a*(n-1)^2+b*d^2
theorem nonvacuous : visit (fun _ _ => 1/2) (1/2) 0 [1,2]=[1,2] := by
  simp [visit]

end BioProblems.Statements.BiopsyThresholdPartition
