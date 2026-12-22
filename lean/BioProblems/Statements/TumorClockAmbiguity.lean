import Mathlib

namespace BioProblems.Statements.TumorClockAmbiguity

/- PMC6969520 · Main text and Methods, 1+sᵢ=mᵢ/(aᵢ d_T μ), driver types · https://pmc.ncbi.nlm.nih.gov/articles/PMC6969520/ -/
noncomputable def count (a d m s t : ℝ) := d*m*(t+(1+s)*(a-t))
theorem nonvacuous : count 4 1 1 2 2=count 4 1 1 4 3 ∧ count 4 1 1 2 2=8 := by
  norm_num [count]

end BioProblems.Statements.TumorClockAmbiguity
