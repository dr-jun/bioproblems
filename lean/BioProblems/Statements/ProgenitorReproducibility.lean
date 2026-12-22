import Mathlib

namespace BioProblems.Statements.ProgenitorReproducibility

/- arXiv:2503.19375 · Methods, Cellular Potts Model, Gene regulatory network and morphogens, Reproducibility score · https://arxiv.org/abs/2503.19375 -/
noncomputable def step (x y f : ℝ) := (948*x+50*y+2.4*f)/1000
theorem nonvacuous : step 0 0 0 = 0 ∧ step 1 1 0 = 0.998 := by norm_num [step]

end BioProblems.Statements.ProgenitorReproducibility
