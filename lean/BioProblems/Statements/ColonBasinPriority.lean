import Mathlib

namespace BioProblems.Statements.ColonBasinPriority

/- PMC5072344 · Genetic algorithm, Fitness formula and attractor basins · https://pmc.ncbi.nlm.nih.gov/articles/PMC5072344/ -/
noncomputable def fitness (n k b : ℝ) := b^3*(n-k)^2*(if b=1 then 2 else 1)

theorem nonvacuous : fitness 5 4 1 = 2 := by norm_num [fitness]

end BioProblems.Statements.ColonBasinPriority
