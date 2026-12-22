import Mathlib

namespace BioProblems.Statements.CancerPathwayHinge

/- PMC2242820 · Methods, regularized multitask learning, display equations e001–e002 and immediately following hinge definition · https://pmc.ncbi.nlm.nih.gov/articles/PMC2242820/ -/
noncomputable def cost (a b c u : ℝ) := a*u^2-2*b*u+c
noncomputable def raw (m : ℝ) := min (1-m) 0
noncomputable def hinge (m : ℝ) := max (1-m) 0

theorem nonvacuous : hinge (-1) = 2 ∧ raw (-1) = 0 := by
  norm_num [hinge,raw]

end BioProblems.Statements.CancerPathwayHinge
