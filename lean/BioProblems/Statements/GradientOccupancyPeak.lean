import Mathlib

namespace BioProblems.Statements.GradientOccupancyPeak

/- PMC3711811 · Figs. 1, 3A, 4 and 5, inline equations e015 and e027 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3711811/ -/
noncomputable def response (A B h g : ℝ) := A*g/(B+h*g)^2
theorem nonvacuous : response 1 1 1 1 = 1/4 ∧ response 1 1 1 2 = 2/9 := by
  norm_num [response]

end BioProblems.Statements.GradientOccupancyPeak
