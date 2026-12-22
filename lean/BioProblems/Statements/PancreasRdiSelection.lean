import Mathlib

namespace BioProblems.Statements.PancreasRdiSelection

/- PMC9372206 · Treatment regimen, Baseline characteristics and grouping, Fig. 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9372206/ -/
noncomputable def rdi (x t r : ℝ) := x/t/r
theorem nonvacuous : rdi 171 250 1 = 0.684 := by norm_num [rdi]

end BioProblems.Statements.PancreasRdiSelection
