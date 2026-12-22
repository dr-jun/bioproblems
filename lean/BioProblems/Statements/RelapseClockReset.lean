import Mathlib

namespace BioProblems.Statements.RelapseClockReset

/- PMC6647838, Methods, transition probabilities, all 23 displays and Fig. 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6647838/ -/
noncomputable def partitionMass (stay cancer other localR distant childL childD : ℝ) :=
  stay+cancer+other+localR*childL+distant*childD
theorem nonvacuous : partitionMass (1/4) (1/4) 0 (1/4) (1/4) 1 1 = 1 := by
  norm_num [partitionMass]

end BioProblems.Statements.RelapseClockReset
