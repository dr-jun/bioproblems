import Mathlib

namespace BioProblems.Statements.PerfusionPruningOrder

/- PMC10903964 · Eqs. (1)–(3), (6)–(10), (16), (20), Table 1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10903964/ -/
noncomputable def frac (f n : ℝ) := f/n
theorem nonvacuous : frac 4 8 < frac 3 5 ∧ frac 3 6 = frac 4 8 := by norm_num [frac]

end BioProblems.Statements.PerfusionPruningOrder
