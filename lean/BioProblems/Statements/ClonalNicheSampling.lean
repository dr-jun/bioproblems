import Mathlib

namespace BioProblems.Statements.ClonalNicheSampling

/- PMC6488293, Fig 2A, Methods, author response and Supplementary file 1, Model Matlab Code steps 1–5 · https://doi.org/10.7554/eLife.39950 -/
def cap (x : ℝ) := min 1 x
theorem nonvacuous : cap 2=1 := by norm_num [cap]

end BioProblems.Statements.ClonalNicheSampling
