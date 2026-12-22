import Mathlib

namespace BioProblems.Statements.CancerProgenitorBalance

/- PMC3357477 · Eqs. 1–4, stem and early progenitor compartments · https://pmc.ncbi.nlm.nih.gov/articles/PMC3357477/ -/
noncomputable def normal (r v x : ℝ) := (r-v)*x
noncomputable def abnormal (r v x y : ℝ) := r*y+v*x

theorem nonvacuous : normal 1 (1/2) 1 = 1/2 ∧ abnormal 1 (1/2) 1 0 = 1/2 :=
  by norm_num [normal,abnormal]

end BioProblems.Statements.CancerProgenitorBalance
