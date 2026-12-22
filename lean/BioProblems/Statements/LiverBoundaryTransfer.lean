import Mathlib

namespace BioProblems.Statements.LiverBoundaryTransfer

/- PMC2747734 · Methods, Finite element method, Results and registration error · https://pmc.ncbi.nlm.nih.gov/articles/PMC2747734/ -/
noncomputable def node (l r f a b : ℝ) := (l*a+r*b+f)/(l+r)
noncomputable def elastic (mu l d : ℝ) := (l+2*mu)*d/(l+4*mu)
noncomputable def energy (k f x : ℝ) := k*x^2/2-f*x

theorem nonvacuous : elastic 1 0 1 = 1/2 ∧ elastic 1 16 1 = 9/10 := by
  norm_num [elastic]

end BioProblems.Statements.LiverBoundaryTransfer
