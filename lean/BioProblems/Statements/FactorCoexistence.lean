import Mathlib

namespace BioProblems.Statements.FactorCoexistence

/- PMC3901545 · Public goods game, spatial updates, gradient of selection, Figs. 1–10 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3901545/ -/
open Finset
def ways (Z i n j : ℕ) := i.choose j * (Z-i-1).choose (n-1-j)
def printed (Z i n j : ℕ) := i.choose j * (Z-j-1).choose (n-1-j)
noncomputable def grad (x : ℝ) :=
  (1-x)^2*(2/7-19/56)+2*x*(1-x)*(3/7-19/56)+x^2*(2/7-19/56)
theorem nonvacuous : grad (1/2) > 0 ∧ grad 1 < 0 := by norm_num [grad]

end BioProblems.Statements.FactorCoexistence
